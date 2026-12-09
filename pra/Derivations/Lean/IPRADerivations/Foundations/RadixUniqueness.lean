import IPRADerivations.Foundations.MixedRadixExpansion
import IPRADerivations.Foundations.RuntimePermutationWords

/-!
# Two numbers with the same radix digits are equal

`eq_of_digits`: for a positive radix `B`, two numbers below `B ^ L` whose digits
`RuntimePermutationWords.digit B · i` agree at every position `i < L` are equal. The inputs are
arbitrary terms in an arbitrary context; the digit hypothesis is a derivation under the position
binder.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SourceCoefficientReductionRadix

open_ipra
open LeanProofs.IPRA.Foundations.MixedRadix (Cd Pl dP inst2_dP)
open LeanProofs.IPRA.Foundations.MixedRadixExpansion (dgB inst2_dgB reencode)
open LeanProofs.IPRA.Foundations.RuntimePermutationWords (digit)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private abbrev radixBody : PTm 2 := sndT (var 1)

private theorem radix_at (i w B : PTm n) : Γ ⊢[PRAAx] inst2 radixBody i (pairT w B) ≐ B := by
  simpa [radixBody, inst2] using snd_pair (Γ := Γ) w B

private theorem places (k w B : PTm n) : Γ ⊢[PRAAx] Pl radixBody k (pairT w B) ≐ pw B k := by
  refine prod_const_of radixBody k B (pairT w B) (.allI (.impI ?_))
  rw [shift_pairT]
  exact radix_at (var 0) (Syn.shift w) (Syn.shift B)

private theorem code_of_word (B L w : PTm n) (hB : Γ ⊢[PRAAx] lt zero B)
    (hw : Γ ⊢[PRAAx] lt w (pw B L)) :
    Γ ⊢[PRAAx] Cd radixBody (dgB radixBody) L (pairT w B) ≐ w := by
  have hpos : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift L) ⟶
      lt zero (inst2 radixBody (var 0) (Syn.shift (pairT w B)))) := by
    refine .allI (.impI ?_)
    rw [shift_pairT]
    have hB' : lt (var 0) (Syn.shift L) :: Γ.map Fm.shift ⊢[PRAAx] lt zero (Syn.shift B) := by
      simpa only [Fm.shift, Syn.shift, subst_lt, ConciseIPRA.PTm.subst_zero] using
        hB.shift.wk (ψ := lt (var 0) (Syn.shift L))
    exact lt_congr (.eqRefl _) (radix_at _ _ _).eqSymm hB'
  have hc : Γ ⊢[PRAAx] lt (fstT (pairT w B)) (Pl radixBody L (pairT w B)) :=
    lt_congr (fst_pair w B).eqSymm (places L w B).eqSymm hw
  exact (reencode hpos hc).eqTrans (fst_pair w B)

private theorem term_at (i w B : PTm n) :
    Γ ⊢[PRAAx] rem (quo (fstT (pairT w B)) (Pl radixBody i (pairT w B))) (inst2 radixBody i (pairT w B)) *
      Pl radixBody i (pairT w B) ≐ digit B w i * pw B i := by
  have d : Γ ⊢[PRAAx] rem (quo (fstT (pairT w B)) (Pl radixBody i (pairT w B)))
      (inst2 radixBody i (pairT w B)) ≐ digit B w i := by
    unfold digit
    ipra_congr (rem (quo (var 0) (var 1)) (var 2) : PTm 3)
      with [fst_pair w B, places i w B, radix_at i w B]
  exact congrMul d (places i w B)

/-- Two numbers below `B ^ L` with equal digits at every position below `L` are equal. -/
theorem eq_of_digits (B L w w' : PTm n) (hB : Γ ⊢[PRAAx] lt zero B)
    (hw : Γ ⊢[PRAAx] lt w (pw B L)) (hw' : Γ ⊢[PRAAx] lt w' (pw B L))
    (hd : lt (var 0) (Syn.shift L) :: Γ.map Fm.shift ⊢[PRAAx]
      digit (Syn.shift B) (Syn.shift w) (var 0) ≐ digit (Syn.shift B) (Syn.shift w') (var 0)) :
    Γ ⊢[PRAAx] w ≐ w' := by
  have codes : Γ ⊢[PRAAx] Cd radixBody (dgB radixBody) L (pairT w B) ≐
      Cd radixBody (dgB radixBody) L (pairT w' B) := by
    refine sum_congr_bounded _ _ _ _ L (.allI (.impI ?_))
    rw [shift_pairT, shift_pairT, inst2_dP, inst2_dP, inst2_dgB, inst2_dgB]
    exact (term_at (var 0) (Syn.shift w) (Syn.shift B)).eqTrans
      ((congrMul hd (.eqRefl _)).eqTrans (term_at (var 0) (Syn.shift w') (Syn.shift B)).eqSymm)
  exact (code_of_word B L w hB hw).eqSymm.eqTrans (codes.eqTrans (code_of_word B L w' hB hw'))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SourceCoefficientReductionRadix
