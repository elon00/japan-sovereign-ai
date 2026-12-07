import LeanVerify.Transitions
namespace LeanVerify
def japan_sovereign_aiWithinQuota (st : NodeGuardState) : Prop :=
  st.spent <= japan_sovereign_aiQuotaCap
end LeanVerify
