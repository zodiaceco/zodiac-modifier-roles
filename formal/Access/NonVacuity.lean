import Access.Run

/-!
# Non-vacuity

Concrete runs, checked by evaluation, that reach the conclusions of the
theorems: an execution commits (with a call made during it), a nested one
is refused, a relayed one commits and its replay is refused, a non-owner
setter is refused. Oracles: keccak256 is a constant (no theorem here
depends on it), the evaluator passes everything, `ecrecover` answers one
fixed signer.
-/

namespace Access
open MultiSend EndToEnd

def nvX : Ext where
  K := fun _ => List.replicate 32 1
  ev := fun _ _ _ cons => some (0, cons)
  uw := fun _ _ _ _ _ _ => none
  ecr := fun _ _ _ _ => 7
  erc := fun _ _ _ _ => false

def nvEnv : Env := ⟨100, 1, 99⟩

/-- Owner 10, evaluator 30 with code, module 7 enabled. -/
def nvW : World :=
  ⟨⟨10, 20, 20, 30, fun a => if a = 1 then 7 else if a = 7 then 1 else 0, fun _ _ => 0, fun _ _ => 0,
    fun _ _ => 0, fun _ => ⟨0, 0, 0, 0, 0⟩, fun _ => 0, fun _ => 0⟩,
    true, fun _ _ => false, false, 0, fun a => if a = 30 then [0xfe] else []⟩

/-- The owner grants role 5 to module 7 with two uses, then allows target 40. -/
def nvSetup : List (Env × Act) :=
  [(nvEnv, .call 10 (.grantRole 7 5 0 0 2) [] false),
   (nvEnv, .call 10 (.scopeTarget 5 40) [] false),
   (nvEnv, .call 11 (.revokeTarget 5 40) [] false),  -- not the owner: refused
   (nvEnv, .call 10 (.allowFunctionGlobally 5 0x11223344 []) [] false)]

def nvData : Bytes := [0x11, 0x22, 0x33, 0x44]

/-- Module 7 executes under role 5; during the call module 7 tries again
    (refused) and renounces role 6. -/
def nvExec : Act :=
  .call 7 (.execWithRole 40 0 nvData 0 5)
    [.call 7 (.execWithRole 40 0 nvData 0 5) [] true, .call 7 (.renounceRole 6) [] false] true

def nvRt : RoleTx := ⟨40, 0, nvData, 0, 5, 7, 0, 1000⟩

def nvSig : Bytes := List.replicate 65 27

theorem nv_setup :
    (runTop nvX nvW nvSetup).2.map (·.2) = [[.owner (.grantRole 7 5 0 0 2)], [.owner (.scopeTarget 5 40)],
      [.owner (.allowFunctionGlobally 5 0x11223344 [])]] := by decide

/-- An execution commits, with one use charged and the nested attempt
    refused; then a relay commits and its replay is refused. -/
theorem nv_exec :
    let w1 := (runTop nvX nvW nvSetup).1
    (stepAct nvX nvEnv w1 nvExec).map (·.2) = some [.begin 7 5, .renounce 7 6, .finish 7 5] ∧
    ((stepAct nvX nvEnv w1 nvExec).map fun p => p.1.s.members 5 7 % 2 ^ 128) = some 1 ∧
    (stepAct nvX nvEnv w1 (.call 50 (.execSigned nvRt nvSig) [] true)).isSome = true ∧
    ((stepAct nvX nvEnv w1 (.call 50 (.execSigned nvRt nvSig) [] true)).bind fun p =>
      stepAct nvX nvEnv p.1 (.call 51 (.execSigned nvRt nvSig) [] true)) = none := by
  decide

end Access
