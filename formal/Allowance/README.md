# Allowances

What a role can spend from an allowance over time, in Roles v3 with the
`evaluator-next` Evaluator: the refill (`Accrual.accrue`), the conversion of
a spend into balance units with decimals and a price adapter (`Units.align`,
`WithinAllowance._ceilDiv`), the consumption list (`WithinAllowance._consume`),
what `Settlement._settle` stores after each execution, and the owner's
`updateAllowance`.

```
cd formal
lake build Allowance
```

Transcribed from `contracts-v3-next` at `cad7518b`.

## The model

`Core.lean` and `Evaluator.lean` transcribe the contracts; each lists its
deviations. `Spec.lean` (the value of a spend, rounding up, refill periods)
is independent of them.

- `accrue`: `k = (now - timestamp) / period` full periods add `refill` each,
  capped at `maxRefill` (a balance already at or above the cap stays), and
  the timestamp moves by `k` periods. `accruedAllowance` is `accrue` on the
  stored allowance.
- `charge`: `ceilDiv(a, b)` of `Units.align(amount, 1, ...)`. A plain amount
  is charged as is. With input decimals `di` and balance decimals `db`, the
  side with fewer decimals is scaled up by `10^|db - di|`. With an adapter,
  the amount is then multiplied by the price (18 decimals; `1e18` for the
  `Literal` `address(0)`) and the other side by `1e18`. An adapter with no
  code, one that reverts or returns other than 32 bytes, and a zero price
  fail with their `PricingAdapter*` status. An overflow in `10 ** e` or a
  checked multiplication is a **panic**: it reverts the whole evaluation,
  inside an `Or` too.
- `consume`: find the record for the key in the incoming list, or start one
  with the balance `accruedAllowance` returns; fail `AllowanceExceeded` if
  the charge exceeds `balance - consumed` (a checked subtraction: a panic if
  `consumed > balance`); else replace or append the record in a copy.
  `consumeAll` runs it for the `WithinAllowance` nodes of the passing path,
  in order.
- `settle`: for each record, re-accrue the stored allowance, revert
  `AllowanceExceeded` if `consumed` exceeds it, store the accrued balance
  minus `consumed` and the accrued timestamp. `exec`: the Evaluator's
  `consumeAll` from an empty list, then `settle`; a failure stores nothing.
- `updateAllowance`: accrue under the old refill, keep that balance
  (not clamped to the new cap), restart the clock at `now` unless the
  accrued timestamp is later.
- `tx`, `run` (`Tx.lean`): one allowance, execution by execution. Proven
  equal to `exec` (`exec_single`, `exec_ok`).

## What is proven

**Charging** (`Charge.lean`)

| Theorem                       | Statement                                                                                                                                                                                                                                                                     |
| ----------------------------- | ----------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------- |
| `charge_ok`                   | A charge that goes through is the spend's value rounded up once: `⌈v·p·10^db / (10^18·10^di)⌉` (`p = 1e18` without an adapter), whatever the two decimals. It is `ideal`, the charge in unbounded arithmetic.                                                                 |
| `charge_status`               | A failing status (adapter failure, zero price) is the one `ideal` gives.                                                                                                                                                                                                      |
| `charge_panic`                | Within `GapOk` (`\|db - di\| < 78`; with an adapter also `di ≤ db + 20`), the contract panics only where unbounded arithmetic fails too or charges more than any `uint128` balance holds: a panic replaces a failure, never a pass. Outside `GapOk` it does not hold (below). |
| `charge_fits_iff`             | A spend fits what is left, `R`, exactly when its value does: `v·p·10^db ≤ R·10^18·10^di`. Rounding never rejects a spend whose value fits.                                                                                                                                    |
| `charge_covers`, `charge_pos` | Each charge is at least the spend's value, less than one balance unit above it, and never 0 for a nonzero amount.                                                                                                                                                             |
| `charged_covers`              | **Rounding does not accumulate in the role's favour.** Over any spends, with any prices and decimals, the total charged is at least the total value, and exceeds it by less than one balance unit per spend.                                                                  |
| `align_den_pos`               | `_ceilDiv` never divides by zero.                                                                                                                                                                                                                                             |

**Accruing** (`Accrue.lean`)

| Theorem         | Statement                                                                                                                                                                                       |
| --------------- | ----------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------- |
| `accrue_eq`     | Closed form of `accrue`.                                                                                                                                                                        |
| `accrue_accrue` | Accruing at `t1` and then at `t2` is accruing at `t2`: when executions, settlements or `accruedAllowance` reads happen does not change the balance.                                             |
| `accrue_cap`    | Refills never raise the balance above `max(balance, maxRefill)`.                                                                                                                                |
| `accrue_bounds` | With the storage word sizes (`uint128` amounts, `uint64` times), the elapsed periods times the period fit `uint64`, `balance + refill·k` fits `uint256`, and the results fit the storage words. |

**The consumption list and settling** (`Consume.lean`)

| Theorem                          | Statement                                                                                                                                                                                                                                   |
| -------------------------------- | ------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------- |
| `consume_wf`, `consume_no_panic` | Records never claim more consumed than their balance, so `balance - consumed` in `_consume` never underflows on a list the Evaluator built. Core starts every execution from an empty list and passes each result on (through a batch too). |
| `consume_words`                  | With a `uint128` balance, `uint128(amount)` and the `uint128` addition in `_consume` never truncate or overflow.                                                                                                                            |
| `consumeAll_ok`                  | A passing path leaves one record per allowance it touched, with the balance `accruedAllowance` gave at the first touch and the sum of that allowance's charges, which fits it.                                                              |
| `settle_keyed`                   | Core then stores, per allowance, the accrued balance minus that sum and the accrued timestamp, and never reverts `AllowanceExceeded`.                                                                                                       |
| `exec_single`                    | For one allowance, an execution through Roles is `tx`, failures included.                                                                                                                                                                   |
| `exec_ok`                        | With any number of allowances, each one moves by `tx` on its own spends and keeps its configuration.                                                                                                                                        |

**Limits** (`Limit.lean`)

| Theorem                                           | Statement                                                                                                                                                                                                                                                                                               |
| ------------------------------------------------- | ------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------- |
| `spending_limit`                                  | **Spending limit.** Over any executions up to time `T`, the role is charged at most the stored balance plus `refill` for each full period from the stored timestamp to `T`.                                                                                                                             |
| `value_limit`                                     | The same bound on the **value** spent, in balance units, across any mix of prices and decimals.                                                                                                                                                                                                         |
| `executions_limit`, `executions_value_limit`      | The same two bounds per allowance, for executions through Roles whose paths spend from several allowances in any order.                                                                                                                                                                                 |
| `settle_limit`                                    | **Core's limit holds whatever the Evaluator returns.** Over any executions with any consumption lists (duplicate keys, made-up balances, more than the allowance holds), the total Core settles on an allowance obeys the same bound.                                                                   |
| `updateAllowance_spec`                            | `updateAllowance` keeps the balance accrued under the old refill and restarts the clock at `max(now, accrued timestamp)`.                                                                                                                                                                               |
| `update_limit`                                    | **No retroactive refill.** Executions under the old refill up to `now`, `updateAllowance` at `now`, executions under the new refill up to `T`: the role is charged at most the starting balance, plus the old refill for the periods up to `now`, plus the new refill for the periods after the update. |
| `update_not_retroactive`, `update_shorter_period` | Examples: an allowance without refill, idle for ten periods, gets nothing from a new refill at the update; a shorter new period does not pay for a partly elapsed old one.                                                                                                                              |

`NonVacuity.lean` (built with the library) shows the hypotheses of the main
theorems hold on concrete spends, paths and histories, that
`spending_limit` and `update_limit` are tight, and gives the panics below.

Axioms: every theorem above depends on at most `propext`,
`Classical.choice` and `Quot.sound`.

## Contract findings

- **Overflows in `Units.align` panic instead of failing with a status, and
  the panic escapes an `Or`.** A panic reverts the whole evaluation, so later
  `Or` / `Some` branches never run. Regression test in
  `allowance-evaluator.spec.ts`: `Or[WithinAllowance(key, amount, 0 → 1
decimals), recipient == 7]` with `amount = 2^255` and `recipient = 7`
  reverts with `Panic(0x11)`; `amount = 100` (over the allowance) passes
  through the second branch. It never lets a spend through.
  - Within `GapOk` the panic only replaces `AllowanceExceeded` or an
    adapter failure (`charge_panic`).
  - With an adapter and `di - db ≥ 21`, a spend that fits panics:
    `NonVacuity.panic_fits` (`di = 58`, `db = 0`, price `1e18`,
    `amount = ⌊2^256 / 10^18⌋ + 1`, worth 12 balance units) and
    `panic_fits_gap21` (the bound is tight).
  - Degenerate decimals panic on every spend, even of 0: an adapter and
    `di - db ≥ 60` (`b * 1e18` overflows, `panic_zero_amount`); any gap
    `≥ 78` (`10 ** 78`, `panic_zero_amount_decimals`). Decimals are `Uint`
    operands and can be read from calldata.
- **`_consume`'s `entry.balance - entry.consumed` cannot underflow through
  Core** (`consume_no_panic`): Core starts from an empty list and passes the
  Evaluator's own output on. It underflows only on a forged list passed to
  `Evaluator.evaluate` directly (`NonVacuity.forged_underflow`, tested), a
  view call that cannot change state.
- **`_ceilDiv` rounds correctly**: it is the exact ceiling
  (`ceilDiv_spec`), the denominator is never 0 (`align_den_pos`), and
  rounding never accumulates in the role's favour (`charged_covers`).

## Tests

Both need the driver (`lake build allowance-model`, root
`DiffAllowance.lean`) and skip without it.

`test/formal/allowance-evaluator.spec.ts` runs `WithinAllowance` in the
`evaluator-next` `Evaluator` (through `MockCore`) against
`Allowance.withinAllowance`:

- Every operand from calldata, one stored condition per unit kind: plain,
  decimals, an adapter from calldata, the unpriced literal.
- Adapters: `MockPricing` at random prices (zero, `1`, `1e18/3`, `2^200`,
  `2^256 - 1` included), reverting, without `getPrice`, returning 64
  bytes, no code, `address(0)`.
- Amounts from 0 to `2^256 - 1`; decimals mostly below 31, sometimes 55–84,
  `2^255` or `2^256 - 1`.
- The incoming list is the previous result (as Core threads it), empty, or
  forged (duplicates, `consumed > balance`).
- Compared: status, panic, and on a pass the returned list.

`test/formal/allowance-core.spec.ts` runs `Roles` with the `evaluator-next`
`Evaluator` against `Allowance.exec`:

- Two allowances per scenario (refill, cap, period; stored timestamp in the
  past, in the future, or from the block). `fn(a, b)` with a
  `WithinAllowance` on `a` and, in an `And`, possibly on `b` (same or other
  allowance), each plain, with decimals (including gaps 58–80), or priced.
- Executions at random block times (simulated at that time with
  `blockOverrides`, then mined at it if they pass); about one step in seven
  is the owner's `updateAllowance`. Before every step, `accruedAllowance`
  at that time against `accrue`.
- A second part runs `Roles` with `TestForgingConsumptionEvaluator`
  (made-up lists: duplicates, foreign balances, `consumed` up to
  `2^128 - 1`, an unconfigured key) against `settle`.
- Compared: outcome (stored, `ConditionViolation(status)`, panic, Core's
  `AllowanceExceeded`) and every allowance's stored balance and timestamp.

Results, 0 differences in each:

| Run                                | Evaluator spends | Roles steps (+ accrual checks) | Forged settlements (+ accrual checks) |
| ---------------------------------- | ---------------- | ------------------------------ | ------------------------------------- |
| defaults (seed 1)                  | 2,000            | 720 (+720)                     | 720 (+720)                            |
| seed 7 (100 rounds; 150 scenarios) | 5,000            | 1,800 (+1,800)                 | 1,800 (+1,800)                        |
| seed 3 (200 rounds; 300 scenarios) | 10,000           | 3,600 (+3,600)                 | 3,600 (+3,600)                        |

Every status the conversion can return was reached (12–16), panics included.
Planted bugs: rounding down in `ceilDiv` (caught by the evaluator test), and
`updateAllowance` keeping the accrued timestamp (caught by the Roles test).

## Covered elsewhere

- **The tree.** That `Engine` threads the list as `consumeAll` over the
  passing path (`And` / `Every` thread; `Or` / `Some` restart) is
  `EndToEnd.evaluate_steps`, on the [`Evaluate`](../Evaluate/README.md)
  model; where evaluation can revert is `Evaluate.evaluate_panic`. The
  limits here do not depend on it: `settle_limit` holds for any list.
- **Operand reading** (`OperandValue`, `Malformed`) is in `Evaluate`; this
  library takes operand values as given.
- **Membership** (uses left) in `_settle` is `EndToEnd.settleMembership_spec`.

## Not covered

- **Price adapters.** A price is whatever the adapter returns; a
  manipulable or stale price makes the value wrong. The proofs take each
  condition's decimals and price as given; nothing checks that conditions
  on one allowance agree on balance decimals, or that decimals match the
  tokens.
- **Owner calls other than `updateAllowance`** between executions
  (`setAllowance` sets the state outright), and allowance changes made by
  the executed call itself (an avatar that owns Roles): Core then settles
  against the changed allowance.
