import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullLiftDualWordActive
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullSeriesLiftPoint

/-! Adding one place value at the fixed radix increments just the selected digit. -/

set_option autoImplicit false
set_option maxHeartbeats 1150000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftDual

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open TerminalFillingTraceLabelCounts (degreeCounts subst_degreeCounts)
open TerminalFillingKronecker (substitutedExponent totalDegree)
open MinorSubst (degreeWord subst_degreeWord)
open ReplayLinear (multiplicity subst_multiplicity)
open private degreeBody degree_body_at exponentBody exponent_body_at from
  IPRADerivations.Foundations.KroneckerSubstitution
open TerminalFillingKronecker (mergeCounts merged_counts_at merge_counts_total_degree merge_counts_exponent)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def placeValue : PTm 2 := pw (var 1) (var 0)

theorem place_value_at (b i : PTm n) : inst2 placeValue i b = pw b i := by
  simp only [placeValue,inst2,pw,subst_ap2,Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one]

theorem place_delta (b i j : PTm n) :
    Γ ⊢[PRAAx] inst2 (dB placeValue) j (pairT i b) ≐ eqb i j * pw b j := by
  rw [inst2_dB,place_value_at]
  exact congrMul (Common.congrEqb (fst_pair _ _) (.eqRefl j))
    (congrAp2 powF (.eqRefl _) (snd_pair _ _))

theorem point_exponent (b N i : PTm n) (hi : Γ ⊢[PRAAx] lt i N) :
    Γ ⊢[PRAAx] substitutedExponent (pointPowers N i one) b N ≐ pw b i := by
  refine Prf.eqTrans ?_ (show Γ ⊢[PRAAx] ap2 (sumF (dB placeValue)) N (pairT i b) ≐ pw b i by
    rw [← place_value_at]; exact sum_delta _ hi)
  refine sum_congr_bounded _ _ _ _ _ ?_
  ipra_enter [hj] using [subst_pointPowers]
  refine (exponent_body_at _ _ _).eqTrans (Prf.eqTrans ?_ (place_delta _ _ _).eqSymm)
  exact congrMul ((point_powers_at _ _ _ _ hj).eqTrans (Common.mul_one_right _)) (.eqRefl _)

theorem digit_of_add (d N e a i k j : PTm n) (w : Γ ⊢[PRAAx] degreeWord d N e k)
    (room : Γ ⊢[PRAAx] le (succ k) d) (hi : Γ ⊢[PRAAx] lt i N)
    (add : Γ ⊢[PRAAx] e + pw (succ d) i ≐ a) (hj : Γ ⊢[PRAAx] lt j N) :
    Γ ⊢[PRAAx] digitAt d N a j ≐ digitAt d N e j + eqb i j := by
  let A := degreeCounts (succ d) e N
  let B := pointPowers N i one
  have h : Γ ⊢[PRAAx] totalDegree (mergeCounts A B N) N ≐ succ k :=
    (merge_counts_total_degree _ _ _).eqTrans
      ((congrAdd w.andE₂ (point_degree _ _ _ hi)).eqTrans (by ipra_ring))
  have address : Γ ⊢[PRAAx] substitutedExponent (mergeCounts A B N) (succ d) N ≐ a :=
    (merge_counts_exponent _ _ _ _).eqTrans
      ((congrAdd w.andE₁ (point_exponent _ _ _ hi)).eqTrans add)
  ipra_rw [address.eqSymm] using [subst_digitAt]
  refine (MinorSubst.degree_word_digit _ _ _ _ (le_congr h.eqSymm (.eqRefl _) room) hj).eqTrans ?_
  exact (merged_counts_at _ _ _ _ hj).eqTrans
    (congrAdd (.eqRefl _) ((point_powers_at _ _ _ _ hj).eqTrans (Common.mul_one_right _)))

theorem positive_of_add (d N e a i k : PTm n) (w : Γ ⊢[PRAAx] degreeWord d N e k)
    (room : Γ ⊢[PRAAx] le (succ k) d) (hi : Γ ⊢[PRAAx] lt i N)
    (add : Γ ⊢[PRAAx] e + pw (succ d) i ≐ a) :
    Γ ⊢[PRAAx] le one (digitAt d N a i) :=
  le_congr (eqb_of_eq (.eqRefl i)) (digit_of_add _ _ _ _ _ _ _ w room hi add hi).eqSymm
    (le_add_left _ _)

#print axioms place_value_at
#print axioms place_delta
#print axioms point_exponent
#print axioms digit_of_add
#print axioms positive_of_add

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftDual
