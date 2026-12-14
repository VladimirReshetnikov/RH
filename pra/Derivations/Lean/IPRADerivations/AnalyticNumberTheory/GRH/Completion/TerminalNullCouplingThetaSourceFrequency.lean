import IPRADerivations.Algebra.FiniteSeries.WordIndicator
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingFrequency
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingSourceWords

/-! The prefactor monomial shifts every exponent in the ordered
coupling product. Count its occurrences on the corresponding
diagonal of the product of two graded tables. -/

set_option autoImplicit false
set_option maxHeartbeats 430000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta

open_ipra
open MinorSubst (volume)
open LeanProofs.IPRA.Algebra.FiniteSeries (word_index_indicator subst_wordIndex)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def hitData (d U P h v t : PTm n) := pairT (pairT d U) (pairT (pairT P h) (pairT v t))
ipra_subst hitData

def hitBody : PTm 2 :=
  let a := fstT (var 1)
  let b := fstT (sndT (var 1))
  let c := sndT (sndT (var 1))
  eqb (fstT c + LeanProofs.IPRA.Algebra.FiniteSeries.wordIndex (fstT a) (sndT a)
    (exponent (fstT b) (var 0)) (sndT b)) (sndT c)

theorem hit_at (d U P h v t i : PTm n) :
    Γ ⊢[PRAAx] inst2 hitBody i (hitData d U P h v t) ≐
      eqb (v + LeanProofs.IPRA.Algebra.FiniteSeries.wordIndex d U (exponent P i) h) t := by
  ipra_eval [hitBody,hitData,subst_eqb,subst_wordIndex,subst_exponent]

/-- Number of occurrences in P at degree h whose index plus the
prefactor position v is the target t. Repeated terms count separately. -/
def gradedFrequency (d U P h v t : PTm n) :=
  ap2 (sumF hitBody) (count P) (hitData d U P h v t)
ipra_subst gradedFrequency [subst_count,subst_hitData]

private theorem right_single_exponent (p P z i : PTm n) (hi : Γ ⊢[PRAAx] lt i (count P)) :
    Γ ⊢[PRAAx] exponent (product p zero zero zero P (single z zero)) i ≐ z + exponent P i := by
  have h0 : Γ ⊢[PRAAx] lt zero (count (single z zero)) :=
    le_congr (.eqRefl one) (count_single _ _).eqSymm (le_refl one)
  have e := product_exponent p zero zero zero P (single z zero) i zero hi h0
  have ix : Γ ⊢[PRAAx] count P * zero + i ≐ i :=
    (congrAdd (mul_zero _) (.eqRefl i)).eqTrans (zero_add i)
  refine .eqTrans ?_ (e.eqTrans (congrAdd (single_exponent _ _) (.eqRefl _)))
  exact congrFst (LeanProofs.IPRA.Foundations.SequenceComposition.entry_congr (.eqRefl _) ix.eqSymm)

theorem right_single_frequency (p P d U z j h k : PTm n) (hd : Γ ⊢[PRAAx] h+k ≐ d) :
    let idx := LeanProofs.IPRA.Algebra.FiniteSeries.wordIndex d U
    Γ ⊢[PRAAx] wordFrequency (product p zero zero zero P (single z zero)) j ≐
      gradedFrequency d U P h (idx z k) (idx j d) := by
  dsimp only [wordFrequency,gradedFrequency]
  have cnt := (product_count (Γ := Γ) p zero zero zero P (single z zero)).eqTrans
    ((congrMul (.eqRefl (count P)) (count_single z zero)).eqTrans (Common.mul_one_right _))
  refine (congrAp2 (sumF frequencyBody) cnt (.eqRefl _)).eqTrans ?_
  refine sum_congr_bounded _ _ _ _ _ ?_
  ipra_enter [hi] with [hd] using [subst_single,subst_product,subst_count,subst_hitData,subst_wordIndex]
  refine (frequency_at _ _ _).eqTrans ?_
  refine (Common.congrEqb (right_single_exponent _ _ _ _ hi) (.eqRefl _)).eqTrans ?_
  refine Prf.eqTrans ?_ (hit_at _ _ _ _ _ _ _).eqSymm
  exact (word_index_indicator _ _ _ _ _ _ _ _ ((add_comm _ _).eqTrans hd)).eqSymm

/-- For an ordered list contributing to total degree d, the frequency
of word j is exactly the number of hits at the graded index of j. -/
theorem source_frequency (a : FamilyNetwork n) (b d A J L z k j : PTm n)
    (hd : Γ ⊢[PRAAx] couplingTotal a.p (chosenExponents a.edges A L) J L + k ≐ d) :
    let U := volume a.Q b a.m
    let P := couplingWords a.p d a.Q b a.m a.edges a.forward A J L
    let h := couplingTotal a.p (chosenExponents a.edges A L) J L
    let idx := LeanProofs.IPRA.Algebra.FiniteSeries.wordIndex d U
    Γ ⊢[PRAAx] wordFrequency (sourceWords a b d A J L z) j ≐
      gradedFrequency d U P h (idx z k) (idx j d) :=
  right_single_frequency _ _ _ _ _ _ _ _ hd

#print axioms hit_at
#print axioms right_single_frequency
#print axioms source_frequency

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
