import IPRADerivations.Foundations.KroneckerDegrees
import IPRADerivations.Foundations.SequenceComposition
import IPRADerivations.Core.Fubini
import IPRADerivations.Core.LogicTactics
import IPRADerivations.Core.EvalTactics

/-! # Exponent vectors supported at one coordinate

The vector supported at i with value q has total degree q. For q = 1 its
exponent is the ith place value. Adding it increments one digit when
the degree stays below the radix. -/

set_option autoImplicit false
set_option maxHeartbeats 1450000
set_option maxRecDepth 7300

namespace LeanProofs.IPRA.Foundations.KroneckerEncoding

open_ipra
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open LeanProofs.IPRA.Foundations.KroneckerDegrees (decode subst_decode decode_at word word_digit)
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalFillingKronecker
  (totalDegree substitutedExponent labelRange mergeCounts subst_mergeCounts merged_counts_at
   merge_counts_total_degree merge_counts_exponent)
open private degreeBody degree_body_at exponentBody exponent_body_at from
  IPRADerivations.Foundations.KroneckerSubstitution

variable {n : ℕ} {Γ : List (Fm PTm n)}

def pointPowers (N i q : PTm n) := sequence (dB (var 1)) N (pairT i q)
ipra_subst pointPowers

theorem point_powers_at (N i q j : PTm n) (hj : Γ ⊢[PRAAx] lt j N) :
    Γ ⊢[PRAAx] entry (pointPowers N i q) j ≐ eqb i j*q := by
  refine (sequence_decode _ hj).eqTrans ?_
  rw [inst2_dB]
  simp only [inst2,Syn.subst_var,Matrix.cons_val_one]
  ipra_rw [fst_pair,snd_pair]

theorem point_degree_eq (N i q : PTm n) :
    Γ ⊢[PRAAx] totalDegree (pointPowers N i q) N ≐ ap2 (sumF (dB (var 1))) N (pairT i q) := by
  apply sum_congr_bounded
  ipra_enter [hj] using [subst_pairT,subst_pointPowers]
  rw [degree_body_at]
  exact sequence_decode _ hj

theorem point_degree (N i q : PTm n) (hi : Γ ⊢[PRAAx] lt i N) :
    Γ ⊢[PRAAx] totalDegree (pointPowers N i q) N ≐ q := by
  refine (point_degree_eq _ _ _).eqTrans ((sum_delta _ hi).eqTrans ?_)
  simp only [inst2,Syn.subst_var,Matrix.cons_val_one]
  exact .eqRefl _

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

theorem digit_of_add (d N e a i k j : PTm n) (w : Γ ⊢[PRAAx] word d N e k)
    (room : Γ ⊢[PRAAx] le (succ k) d) (hi : Γ ⊢[PRAAx] lt i N)
    (add : Γ ⊢[PRAAx] e + pw (succ d) i ≐ a) (hj : Γ ⊢[PRAAx] lt j N) :
    Γ ⊢[PRAAx] entry (decode (succ d) a N) j ≐ entry (decode (succ d) e N) j + eqb i j := by
  let A := decode (succ d) e N
  let B := pointPowers N i one
  have h : Γ ⊢[PRAAx] totalDegree (mergeCounts A B N) N ≐ succ k :=
    (merge_counts_total_degree _ _ _).eqTrans
      ((congrAdd w.andE₂ (point_degree _ _ _ hi)).eqTrans (by ipra_ring))
  have address : Γ ⊢[PRAAx] substitutedExponent (mergeCounts A B N) (succ d) N ≐ a :=
    (merge_counts_exponent _ _ _ _).eqTrans
      ((congrAdd w.andE₁ (point_exponent _ _ _ hi)).eqTrans add)
  ipra_rw [address.eqSymm] using [subst_entry,subst_decode]
  refine (word_digit _ _ _ _ (le_congr h.eqSymm (.eqRefl _) room) hj).eqTrans ?_
  exact (merged_counts_at _ _ _ _ hj).eqTrans
    (congrAdd (.eqRefl _) ((point_powers_at _ _ _ _ hj).eqTrans (Common.mul_one_right _)))

theorem positive_of_add (d N e a i k : PTm n) (w : Γ ⊢[PRAAx] word d N e k)
    (room : Γ ⊢[PRAAx] le (succ k) d) (hi : Γ ⊢[PRAAx] lt i N)
    (add : Γ ⊢[PRAAx] e + pw (succ d) i ≐ a) :
    Γ ⊢[PRAAx] le one (entry (decode (succ d) a N) i) :=
  le_congr (eqb_of_eq (.eqRefl i)) (digit_of_add _ _ _ _ _ _ _ w room hi add hi).eqSymm
    (le_add_left _ _)

theorem sum_point (f : PTm 2) (x N i q : PTm n) (hi : Γ ⊢[PRAAx] lt i N)
    (h : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶
      inst2 f (var 0) (Syn.shift x) ≐ eqb (Syn.shift i) (var 0) * Syn.shift q)) :
    Γ ⊢[PRAAx] ap2 (sumF f) N x ≐ q := by
  refine Prf.eqTrans ?_ (point_degree N i q hi)
  apply sum_congr_bounded f degreeBody
  ipra_enter [hj] using [subst_pointPowers]
  rw [degree_body_at]
  have eq := h.allOpen.wk.impE hj
  exact eq.eqTrans (point_powers_at _ _ _ _ hj).eqSymm

#print axioms sum_point
#print axioms place_value_at
#print axioms place_delta
#print axioms point_exponent
#print axioms digit_of_add
#print axioms positive_of_add

#print axioms point_powers_at
#print axioms point_degree_eq
#print axioms point_degree

end LeanProofs.IPRA.Foundations.KroneckerEncoding
