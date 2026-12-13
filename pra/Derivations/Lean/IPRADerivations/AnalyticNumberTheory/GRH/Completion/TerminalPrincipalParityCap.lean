import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalPrincipalParity
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalPrincipalPlaces

/-! The ramified and odd inert rows together obey the odd-power geometric
bound 2p/(p²−1). It survives both the unit mask and the class-one sum. -/

set_option autoImplicit false
set_option maxHeartbeats 1280000
set_option maxRecDepth 7200

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalDeterminantProduct

open_ipra
open LeanProofs.IPRA.Analysis
open SignedGammaWindowSelection.Grid (scalarAt)
open Products (fact)
open TerminalOriginalPrimeExponent (SourceData)
open TerminalGainPrice (at_variable)
open GaussianRootSchedule (binaryLength)
open TerminalOriginalPrimeGainSum (data subst_data aBody a_body_at localSum unitMask)
open TerminalGainClassCount (rawBody raw_at raw_count)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem local_parity_cap (d p Q places x N b Y τ : PTm n) (hp : Γ ⊢[PRAAx] le two p) :
    Γ ⊢[PRAAx] le (monus p one*(p+one)*localSum N (data d p Q places x N b) Y τ)
      (two*p*fact N*Y) := by
  let v := pairT (pairT d p) (fact N)
  have shift := skip_zero (Γ := Γ) d p Q places x N b Y τ
  have step := parity_total d p Q places x N b Y τ hp
  have start := parity_start d p (fact N) hp
  have last := zero_le (Γ := Γ) (inst2 parityBody (binaryLength N) v)
  have bal := sum_shift_balance (Γ := Γ) parityBody (binaryLength N) v
  dsimp only at step
  ipra_le 𝔞 (monus p one*(p+one))*sl shift + sl step + 𝔞 Y*sl start +
    𝔞 Y*sl last with 𝔞 Y*natEq bal

private theorem scale_mask (D S u v F Y : PTm n) (hu : Γ ⊢[PRAAx] le u one)
    (h : Γ ⊢[PRAAx] le (D*S) (F*Y)) :
    Γ ⊢[PRAAx] le (D*(u*v*S)) (F*v*Y) := by
  ipra_le 𝔞 (u*v)*sl h + 𝔞 (F*v*Y)*sl hu

theorem class_parity_cap (d p q Q C places x N b c : PTm n)
    (hp : Γ ⊢[PRAAx] le two p) (hq : Γ ⊢[PRAAx] le two q) (read : Γ ⊢[PRAAx] Q ≐ c*q) :
    Γ ⊢[PRAAx] le
      (monus p one*(p+one)*ap2 (sumF aBody) Q (pairT (data d p C places x N b) (pairT q (x*b))))
      (two*p*fact N*c*(x*b)) := by
  have count := (congrAp2 (sumF rawBody) read (.eqRefl q)).eqTrans (raw_count q c hq)
  refine le_congr (.eqRefl _) (congrMul (congrMul (.eqRefl _) count) (.eqRefl _)) ?_
  ipra_sum_lin on Q [_hi] with [hp] using [subst_data,fact,subst_ap2]
  ipra_scope τ sh Δ shifting [d,p,q,C,places,x,N,b]
  rw [raw_at]
  exact le_congr (congrMul (.eqRefl _) (a_body_at d' p' q' C' places' x' N' b' τ).eqSymm)
    (.eqRefl _) (scale_mask _ _ (unitMask C' τ) _ _ _ (Common.eqb_le_one _ _)
      (local_parity_cap d' p' C' places' x' N' b' (x'*b') τ hp))

theorem principal_parity_at (z : SourceData) (p y c : PTm n)
    (hp : Γ ⊢[PRAAx] le two p) (hq : Γ ⊢[PRAAx] le two (scalarAt z.modulus y))
    (read : Γ ⊢[PRAAx] scalarAt z.conductor y ≐ c*scalarAt z.modulus y) :
    Γ ⊢[PRAAx] le (monus p one*(p+one)*inst2 (principal z) p y)
      (two*p*fact (scalarAt z.far y)*c*(scalarAt z.near y*scalarAt z.base y)) := by
  rw [principal_at]
  exact class_parity_cap _ _ _ _ _ _ _ _ _ _ hp hq read

#print axioms local_parity_cap
#print axioms class_parity_cap
#print axioms principal_parity_at

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalDeterminantProduct
