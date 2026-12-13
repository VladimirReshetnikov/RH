import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalPrincipalLocal
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalDeterminantUnits
import IPRADerivations.AnalyticNumberTheory.GRH.Terminal.Source.Products.TerminalGainClassCount

/-! Only one residue in each block of length q contributes. An upper bound
uses the raw class count, so does not require a test on lifted units. -/

set_option autoImplicit false
set_option maxHeartbeats 780000
set_option maxRecDepth 7200

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalDeterminantProduct

open_ipra
open LeanProofs.IPRA.Analysis
open SignedGammaWindowSelection.Grid (scalarAt)
open Products (fact)
open TerminalOriginalPrimeExponent (SourceData)
open TerminalGainPrice (at_variable)
open TerminalOriginalPrimeGainSum (data subst_data aBody a_body_at localSum unitMask classOneMask)
open TerminalGainClassCount (rawBody raw_at raw_count)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem masked (p S u v F Y : PTm n) (hu : Γ ⊢[PRAAx] le u one)
    (h : Γ ⊢[PRAAx] le (monus p one*S) (two*F*Y)) :
    Γ ⊢[PRAAx] le (monus p one*(u*v*S)) (two*F*v*Y) := by
  ipra_le 𝔞 (u*v)*sl h + 𝔞 (two*F*v*Y)*sl hu

theorem class_cap (d p q Q C places x N b c : PTm n)
    (hp : Γ ⊢[PRAAx] le two p) (hq : Γ ⊢[PRAAx] le two q) (read : Γ ⊢[PRAAx] Q ≐ c*q) :
    Γ ⊢[PRAAx] le
      (monus p one*ap2 (sumF aBody) Q (pairT (data d p C places x N b) (pairT q (x*b))))
      (two*fact N*c*(x*b)) := by
  have count := (congrAp2 (sumF rawBody) read (.eqRefl q)).eqTrans (raw_count q c hq)
  refine le_congr (.eqRefl _) (congrMul (congrMul (.eqRefl _) count) (.eqRefl _)) ?_
  ipra_sum_lin on Q [_hi] with [hp] using [subst_data,fact,subst_ap2]
  ipra_scope τ sh Δ shifting [d,p,q,C,places,x,N,b]
  rw [raw_at]
  exact le_congr (congrMul (.eqRefl _) (a_body_at d' p' q' C' places' x' N' b' τ).eqSymm)
    (.eqRefl _) (masked p' _ (unitMask C' τ) _ _ _ (Common.eqb_le_one _ _)
      (local_cap d' p' C' places' x' N' b' (x'*b') τ hp))

theorem principal_cap_at (z : SourceData) (p y c : PTm n)
    (hp : Γ ⊢[PRAAx] le two p) (hq : Γ ⊢[PRAAx] le two (scalarAt z.modulus y))
    (read : Γ ⊢[PRAAx] scalarAt z.conductor y ≐ c*scalarAt z.modulus y) :
    Γ ⊢[PRAAx] le (monus p one*inst2 (principal z) p y)
      (two*fact (scalarAt z.far y)*c*(scalarAt z.near y*scalarAt z.base y)) := by
  rw [principal_at]
  exact class_cap _ _ _ _ _ _ _ _ _ _ hp hq read

theorem principal_cap (z : SourceData) (p c : PTm 1) {Δ : List (Fm PTm 1)}
    (hp : Δ ⊢[PRAAx] le two p) (hq : Δ ⊢[PRAAx] le two z.modulus)
    (read : Δ ⊢[PRAAx] z.conductor ≐ c*z.modulus) :
    Δ ⊢[PRAAx] le (p*inst2 (principal z) p (var 0))
      (num 4*fact z.far*c*(z.near*z.base)) := by
  have h := principal_cap_at (Γ := Δ) z p (var 0) c hp
    (by rw [at_variable]; exact hq) (by simp only [at_variable]; exact read)
  simp only [at_variable] at h
  refine le_congr (.eqRefl _) (by ipra_ring)
    (double_cap p _ (fact z.far*c*(z.near*z.base)) hp ?_)
  exact le_congr (.eqRefl _) (by ipra_ring) h

#print axioms class_cap
#print axioms principal_cap_at
#print axioms principal_cap

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalDeterminantProduct
