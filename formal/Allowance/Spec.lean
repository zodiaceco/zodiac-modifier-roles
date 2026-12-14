/-!
# Allowances: specification

Independent of the contracts. What a spend is worth, and what a role may
spend over time.

* A spend of `v` input units with `di` decimals, at a price `p` with 18
  decimals, into a balance with `db` decimals is worth
  `v · p · 10^db / (10^18 · 10^di)` balance units. `IsCeil n d c`: `c` is
  that value rounded up, `n / d` with `n = v · p · 10^db`,
  `d = 10^18 · 10^di`.
* `worth K`: the same value times `10^(18 + K)`, an exact natural number
  for input decimals up to `K`.
* `periods`: full refill periods between two times.
-/

namespace Allowance.Spec

/-- `c` is `n / d` rounded up. -/
def IsCeil (n d c : Nat) : Prop := n ≤ c * d ∧ c * d < n + d

/-- A spend's value: `v` units with `di` decimals at price `p` (18
    decimals) into `db` balance decimals. -/
structure Value where
  v : Nat
  p : Nat
  db : Nat
  di : Nat
deriving Repr

def Value.num (x : Value) : Nat := x.v * x.p * 10 ^ x.db
def Value.den (x : Value) : Nat := 10 ^ 18 * 10 ^ x.di

/-- The value times `10^(18 + K)`: exact for `di ≤ K`. -/
def Value.worth (K : Nat) (x : Value) : Nat := x.v * x.p * 10 ^ x.db * 10 ^ (K - x.di)

/-- Full periods from `t0` to `t` (none without a refill period). -/
def periods (period t0 t : Nat) : Nat := if period = 0 then 0 else (t - t0) / period

end Allowance.Spec
