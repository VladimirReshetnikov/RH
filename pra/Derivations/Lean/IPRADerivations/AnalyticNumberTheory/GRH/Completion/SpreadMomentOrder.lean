import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadRealTrace

/-! Cancel a common multiplicity in two squared norms, even when
the two matrices were cleared at different positive denominators. -/

set_option autoImplicit false
set_option maxHeartbeats 240000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadMomentOrder

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalHorner (scalar_congr scalar_rescale)
open GaussianRationalMetric (qsub comparison_of_cleared)
open GaussianPositiveRealArithmetic (positive)
open RationalArithmetic (represents)
open RationalArgmin (rationalLE)
open SpreadRealTrace (reads compare)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem scale (q a E F : PTm n) (h : Γ ⊢[PRAAx] reads q (ZT.ofNat a) E) :
    Γ ⊢[PRAAx] reads q (ZT.ofNat (a*F)) (E*F) := by
  refine scalar_congr (.eqRefl _) ?_ (.eqRefl _) (scalar_rescale _ _ _ _ h)
  exact ZT.derive (by rw [ZT.toZ_mul,ZT.toZ_ofNat,ZT.toZ_ofNat,ZT.toZ_ofNat,Q.mk_mul,map_mul])

theorem transfer (A B q r a b E F G : PTm n)
    (hG : Γ ⊢[PRAAx] le one G) (hE : Γ ⊢[PRAAx] le one E) (hF : Γ ⊢[PRAAx] le one F)
    (ha : Γ ⊢[PRAAx] represents A (ZT.ofNat a) E) (hb : Γ ⊢[PRAAx] represents B (ZT.ofNat b) F)
    (hq : Γ ⊢[PRAAx] reads q (ZT.ofNat (G*a)) E)
    (hr : Γ ⊢[PRAAx] reads r (ZT.ofNat (G*b)) F)
    (h : Γ ⊢[PRAAx] positive (qsub r q)) :
    Γ ⊢[PRAAx] rationalLE A B := by
  have k : Γ ⊢[PRAAx] reads r (ZT.ofNat ((G*b)*E)) (E*F) :=
    scalar_congr (.eqRefl _) (ZT.derive rfl) (mul_comm F E) (scale r _ F E hr)
  have u : Γ ⊢[PRAAx] le ((G*a)*F+zero) ((G*b)*E+zero) :=
    SpreadRealTrace.compare r q (E*F) _ _ (Common.one_le_mul _ _ hE hF) k (scale q _ E F hq) h
  apply comparison_of_cleared _ _ _ _ _ _ hE hF ha hb
  apply Common.mul_cancel_le hG
  exact le_congr (by ipra_ring) (by ipra_ring) u

#print axioms transfer

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadMomentOrder
