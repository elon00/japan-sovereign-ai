import LeanVerify.Invariants
namespace LeanVerify
theorem japan_sovereign_ai_paused_fail_closed (st : NodeGuardState) (n c : Nat) (sig : Bool)
    (hP : st.paused = true) : japan_sovereign_aiExecute st n c sig = none := by
  simp [japan_sovereign_aiExecute, hP]

theorem japan_sovereign_ai_bad_sig_fail_closed (st : NodeGuardState) (n c : Nat) :
    japan_sovereign_aiExecute st n c false = none := by
  simp [japan_sovereign_aiExecute]

theorem japan_sovereign_ai_replay_rejected (st : NodeGuardState) (n c : Nat) (sig : Bool)
    (hSeen : st.usedNonces.contains n = true) : japan_sovereign_aiExecute st n c sig = none := by
  unfold japan_sovereign_aiExecute
  rw [hSeen]
  simp
end LeanVerify
