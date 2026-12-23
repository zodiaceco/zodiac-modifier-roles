# Security properties

The properties the evaluator (`contracts/evaluator`) holds, and what each one rests
on.

## 1. Calldata is proven canonical before any rule runs

One upfront pass (`AbiScanner.scan`) validates the whole calldata against the
declared shape: bounds, contiguous in-order tails, zero padding on `bytes`,
exact length on `Buffer`s, and failed variant branches cleared. Rules never
see malformed or ambiguous encodings, so the evaluator and the target contract
cannot read the same calldata differently.

## 2. Structure and logic cannot interact

The shape tree (`Word`, `Buffer`, `Tuple`, `Array`) is separate from the rule
tree. A node is either structure or logic, never both. Shapes say where
values sit in calldata; rules say what must hold of them. `Integrity` checks
each tree on its own terms (see `integrity.md`).

## 3. A rule means the same thing wherever it sits

A rule reads its operands by shape index, not by its position in the tree. It
can be reviewed and reasoned about in isolation.

## 4. The evaluator cannot change state or overdraw allowances

The evaluator is a stateless `IEvaluator` that Core calls via staticcall. It
returns a status and the allowance consumptions; Core settles them, and only
when the call succeeds.

## 5. Simplifying the scanner

The upfront pass in §1 is stricter than safety requires. This section states
what safety requires, so the scanner can do less without weakening §1's
conclusion.

### What safety requires

Roles forwards `data` to the target unchanged and settles allowances only if
the call succeeds. A call that reverts changes nothing, so the only way to
cheat is to make the evaluator and the target read different values from the
same bytes.

Every accepted call must satisfy:

- **Same bytes.** Each value a rule reads sits where the target's decoder
  finds it: reached through the same offsets, and never outside the `bytes`
  payload that contains it.
- **One encoding for raw reads.** When a rule reads a dynamic `Tuple` or
  `Array` as bytes, that value is canonically encoded: tails contiguous and in
  order, zero padding. Equal values then have equal bytes, and nothing can
  hide inside.
- **Nothing after the arguments.** `data`, and each nested `Buffer` a rule
  looks into, ends exactly where its last argument ends, with zero padding
  there. A variant `Buffer` branch that does not fit is cleared.
- **Fail closed.** Anything a rule reads that cannot be located is denied as
  `Malformed`. Unreadable never means allowed.

Nothing is required of bytes no rule reads.

This assumes the target decodes its arguments the way solc does: it follows
each head offset from the start of the enclosing tuple or array body, and
reverts when one is out of bounds.

### The test a simplification must pass

A simplification may change how and when something is checked, never which
calls are accepted beyond the four points above. It is safe if both hold:

1. **No unsafe call becomes accepted.** Every call the new code accepts still
   satisfies the four points.
2. **No honest call becomes rejected.** Every canonically encoded call that
   satisfies the rules is still accepted.

Rejecting more is always safe. Accepting more is safe only if the newly
accepted calls still satisfy the four points.

### How to state one

- **Change:** what check is removed, weakened, or moved.
- **Newly accepted:** which calls pass now that were denied before. If none,
  stop here.
- **Why they are safe:** for each of the four points, why it still holds for
  those calls.
- **Newly rejected:** which calls are denied now that passed before, and why
  none of them is canonical.
- **Evidence:** a test showing a newly accepted call, and a test showing an
  attack that is still denied.
