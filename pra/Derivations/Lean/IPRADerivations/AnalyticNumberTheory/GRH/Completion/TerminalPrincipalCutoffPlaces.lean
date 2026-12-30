import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalPrincipalCutoff
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalPrincipalParityCap
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalStandardTail

/-! # The principal sum near the far cutoff

The local estimate has a common factor (N−p)₊ at every place.
Keeping it outside the sum leaves the same raw class count c. -/

set_option autoImplicit false
set_option maxHeartbeats 2550000
set_option maxRecDepth 27200

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalDeterminantProduct

open_ipra

open LeanProofs.IPRA.Analysis
open SignedGammaWindowSelection.Grid (scalarAt)
open Products (fact)
open TerminalOriginalPrimeExponent (SourceData)
open TerminalOriginalPrimeGainSum (data subst_data aBody a_body_at unitMask)
open TerminalGainClassCount (rawBody raw_at raw_count)
open TerminalStandardTail (valid)
open private scale_mask from IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalPrincipalParityCap

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem cutoff_class (d p q Q C places x N b c : PTm n)
    (hp : Γ ⊢[PRAAx] le two p) (hq : Γ ⊢[PRAAx] le two q) (read : Γ ⊢[PRAAx] Q ≐ c*q)
    (hQ : Γ ⊢[PRAAx] le one C) (hx : Γ ⊢[PRAAx] le one x) (hN : Γ ⊢[PRAAx] le x N)
    (hb : Γ ⊢[PRAAx] le one b) (div : Γ ⊢[PRAAx] dvd (C*N) b) :
    Γ ⊢[PRAAx] le
      (monus p one*N*ap2 (sumF aBody) Q (pairT (data d p C places x N b) (pairT q (x*b))))
      (two*monus N p*fact N*c*(x*b)) := by
  have count := (congrAp2 (sumF rawBody) read (.eqRefl q)).eqTrans (raw_count q c hq)
  refine le_congr (.eqRefl _) (congrMul (congrMul (.eqRefl _) count) (.eqRefl _)) ?_
  ipra_sum_lin on Q [_hi] with [hp,hQ,hx,hN,hb,div] using [subst_data,fact,subst_ap2]
  ipra_scope τ sh Δ shifting [d,p,q,C,places,x,N,b]
  rw [raw_at]
  exact le_congr (congrMul (.eqRefl _) (a_body_at d' p' q' C' places' x' N' b' τ).eqSymm)
    (.eqRefl _) (scale_mask _ _ (unitMask C' τ) _ _ _ (Common.eqb_le_one _ _)
      (cutoff_local d' p' C' places' x' N' b' (x'*b') τ hp hQ hx hN hb div (le_refl _)))

theorem cutoff_principal (z : SourceData) (p y c : PTm n)
    (ok : Γ ⊢[PRAAx] valid z y) (hp : Γ ⊢[PRAAx] le two p)
    (hq : Γ ⊢[PRAAx] le two (scalarAt z.modulus y))
    (read : Γ ⊢[PRAAx] scalarAt z.conductor y ≐ c*scalarAt z.modulus y) :
    let N := scalarAt z.far y
    Γ ⊢[PRAAx] le (p*(N*inst2 (principal z) p y))
      (num 4*(monus N p*fact N*c*(scalarAt z.near y*scalarAt z.base y))) := by
  intro N
  unfold valid at ok
  ipra_rcases ok as ⟨hQ,hx,hN,hb,div,_⟩
  rw [principal_at]
  apply double_cap _ _ _ hp
  exact le_congr (mul_assoc _ _ _) (by ipra_ring)
    (cutoff_class (scalarAt z.twist y) p _ _ _ (scalarAt z.places y) _ N _ c hp hq read hQ hx hN hb div)

#print axioms cutoff_class
#print axioms cutoff_principal

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalDeterminantProduct
