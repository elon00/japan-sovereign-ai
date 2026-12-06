import LeanVerify.Security
namespace LeanVerify
theorem japan_sovereign_ai_exec_preserves_quota (st st' : NodeGuardState) (n c : Nat) (sig : Bool)
    (hOk : japan_sovereign_aiExecute st n c sig = some st') :
    japan_sovereign_aiWithinQuota st' ∧ st'.spent = st.spent + c := by
  unfold japan_sovereign_aiExecute at hOk
  split at hOk
  · contradiction
  · rename_i hCond
    simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq, not_or] at hCond
    injection hOk with hEq
    subst hEq
    exact ⟨Nat.le_of_not_lt hCond.2, rfl⟩
end LeanVerify
