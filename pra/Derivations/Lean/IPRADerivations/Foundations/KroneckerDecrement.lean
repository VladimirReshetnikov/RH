import IPRADerivations.Core.InductTactics
import IPRADerivations.Foundations.KroneckerCoordinates
import IPRADerivations.Foundations.KroneckerDigits

/-! # Removing one occurrence from a radix encoding

A positive digit can be lowered by subtracting its place value. This
needs only the digit bounds, even if the total degree exceeds the radix. -/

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

def subtractBody : PTm 2 :=
  monus (entry (fstT (var 1)) (var 0)) (eqb (sndT (var 1)) (var 0))

def subtractAt (A N i : PTm n) := sequence subtractBody N (pairT A i)
ipra_subst subtractAt [subst_sequence]

theorem subtract_at (A N i j : PTm n) (hj : Γ ⊢[PRAAx] lt j N) :
    Γ ⊢[PRAAx] entry (subtractAt A N i) j ≐ monus (entry A j) (eqb i j) := by
  refine (sequence_decode _ hj).eqTrans ?_
  ipra_eval [subtractBody,subst_entry,subst_eqb]

theorem subtract_digit (A N i j : PTm n) (pos : Γ ⊢[PRAAx] le one (entry A i))
    (hj : Γ ⊢[PRAAx] lt j N) :
    Γ ⊢[PRAAx] entry (subtractAt A N i) j + eqb i j ≐ entry A j := by
  have h : Γ ⊢[PRAAx] le (eqb i j) (entry A j) := by
    ipra_cases (eq_or_ne i j) as [e,ne] with [pos]
    · exact le_congr (eqb_of_eq e).eqSymm (entry_congr (.eqRefl _) e) pos
    exact le_congr (eqb_of_ne ne).eqSymm (.eqRefl _) (zero_le _)
  exact (congrAdd (subtract_at _ _ _ _ hj) (.eqRefl _)).eqTrans
    ((add_comm _ _).eqTrans (eq_add_of_le h).eqSymm)

theorem merge_subtract_at (A N i j : PTm n) (pos : Γ ⊢[PRAAx] le one (entry A i))
    (hj : Γ ⊢[PRAAx] lt j N) :
    Γ ⊢[PRAAx] entry (mergeCounts (subtractAt A N i) (pointPowers N i one) N) j ≐ entry A j := by
  refine (merged_counts_at _ _ _ _ hj).eqTrans (Prf.eqTrans ?_ (subtract_digit _ _ _ _ pos hj))
  exact congrAdd (.eqRefl _) ((point_powers_at _ _ _ _ hj).eqTrans (Common.mul_one_right _))

theorem subtract_degree (A N i : PTm n) (hi : Γ ⊢[PRAAx] lt i N)
    (pos : Γ ⊢[PRAAx] le one (entry A i)) :
    Γ ⊢[PRAAx] totalDegree (subtractAt A N i) N + one ≐ totalDegree A N := by
  refine (congrAdd (.eqRefl _) (point_degree _ _ _ hi).eqSymm).eqTrans
    ((merge_counts_total_degree _ _ _).eqSymm.eqTrans ?_)
  refine sum_congr_bounded _ _ _ _ _ ?_
  ipra_enter [hj] with [pos] using [subst_subtractAt,subst_pointPowers,subst_entry,
    subst_mergeCounts]
  rw [degree_body_at,degree_body_at]
  exact merge_subtract_at _ _ _ _ pos hj

theorem subtract_exponent (A b N i : PTm n) (hi : Γ ⊢[PRAAx] lt i N)
    (pos : Γ ⊢[PRAAx] le one (entry A i)) :
    Γ ⊢[PRAAx] substitutedExponent (subtractAt A N i) b N + pw b i ≐
      substitutedExponent A b N := by
  refine (congrAdd (.eqRefl _) (point_exponent _ _ _ hi).eqSymm).eqTrans
    ((merge_counts_exponent _ _ _ _).eqSymm.eqTrans ?_)
  refine sum_congr_bounded _ _ _ _ _ ?_
  ipra_enter [hj] with [pos] using [subst_subtractAt,subst_pointPowers,subst_entry,
    subst_mergeCounts]
  exact (exponent_body_at _ _ _).eqTrans ((congrMul (merge_subtract_at _ _ _ _ pos hj)
    (.eqRefl _)).eqTrans (exponent_body_at _ _ _).eqSymm)

theorem lower_encoded (b j N v : PTm n)
    (hb : Γ ⊢[PRAAx] le one b) (hj : Γ ⊢[PRAAx] lt j (pw b N))
    (hv : Γ ⊢[PRAAx] lt v N) (pos : Γ ⊢[PRAAx] le one (entry (decode b j N) v)) :
    Γ ⊢[PRAAx] substitutedExponent (subtractAt (decode b j N) N v) b N + pw b v ≐ j :=
  (subtract_exponent _ _ _ _ hv pos).eqTrans (reencode_degree _ _ _ hb hj)

theorem place_le_index (b j N v : PTm n)
    (hb : Γ ⊢[PRAAx] le one b) (hj : Γ ⊢[PRAAx] lt j (pw b N))
    (hv : Γ ⊢[PRAAx] lt v N) (pos : Γ ⊢[PRAAx] le one (entry (decode b j N) v)) :
    Γ ⊢[PRAAx] le (pw b v) j :=
  le_congr (.eqRefl _) (lower_encoded b j N v hb hj hv pos) (le_add_left _ _)

theorem subtract_range (A N b v : PTm n) (h : Γ ⊢[PRAAx] labelRange A N b) :
    Γ ⊢[PRAAx] labelRange (subtractAt A N v) N b := by
  unfold labelRange
  ipra_enter [ht] using [subst_subtractAt,subst_entry]
  have high := h.allOpen.wk.impE ht
  exact lt_congr (subtract_at _ _ _ _ ht).eqSymm (.eqRefl _)
    (lt_of_le_of_lt (Common.monus_le_self _ _) high)

theorem lower_digit (b j N v t : PTm n)
    (hb : Γ ⊢[PRAAx] le one b) (hj : Γ ⊢[PRAAx] lt j (pw b N))
    (hv : Γ ⊢[PRAAx] lt v N) (pos : Γ ⊢[PRAAx] le one (entry (decode b j N) v))
    (ht : Γ ⊢[PRAAx] lt t N) :
    Γ ⊢[PRAAx] entry (decode b (monus j (pw b v)) N) t + eqb v t ≐
      entry (decode b j N) t := by
  let A := decode b j N
  have bound := subtract_range A N b v (degree_digit_range b N j hb)
  have code := lower_encoded b j N v hb hj hv pos
  have eq := (congrMonus code.eqSymm (.eqRefl (pw b v))).eqTrans (add_monus _ _)
  refine Prf.eqTrans (congrAdd ?_ (.eqRefl _)) (subtract_digit _ _ _ _ pos ht)
  ipra_rw [eq] using [subst_entry,subst_decode]
  exact (decode_at _ _ _ _ ht).eqTrans (entry_exponent_digit _ _ _ _ bound ht)

#print axioms lower_encoded
#print axioms place_le_index
#print axioms subtract_range
#print axioms lower_digit

#print axioms subtract_at
#print axioms subtract_digit
#print axioms merge_subtract_at
#print axioms subtract_degree
#print axioms subtract_exponent

end LeanProofs.IPRA.Foundations.KroneckerEncoding
