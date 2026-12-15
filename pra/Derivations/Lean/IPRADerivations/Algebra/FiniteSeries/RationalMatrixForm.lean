import IPRADerivations.Algebra.FiniteSeries.RationalFormProduct
import IPRADerivations.Algebra.FiniteSeries.MatrixPrograms

/-! # Rational linear forms from the rows of a matrix

For each packed position, sum the entries whose variable is stored
there. The comparison only asks for residues of the scalar entries
and a common unit for the two presentations of the coefficient ring. -/

set_option autoImplicit false
set_option maxHeartbeats 1900000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Fermat (subst_prime)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open LeanProofs.IPRA.Analysis.RationalArithmetic (select subst_select select_one select_zero)
open LeanProofs.IPRA.Analysis.RationalGaussianEmbedding (scalarZero subst_scalarZero)
open LeanProofs.IPRA.Analysis.RationalFiniteSum (sum subst_sum)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def variableCell (d U A i u : PTm n) :=
  select (eqb (wordIndex d U (pw (succ d) u) one) i) scalarZero (entry A u)
ipra_subst variableCell [subst_select,subst_eqb,subst_wordIndex,pw,subst_scalarZero,subst_entry]

def variableCellBody : PTm 2 :=
  let t := fstT (var 1)
  let v := sndT (var 1)
  variableCell (fstT t) (sndT t) (fstT v) (sndT v) (var 0)

theorem variable_cell_at (d U A i u : PTm n) :
    Γ ⊢[PRAAx] inst2 variableCellBody u (pairT (pairT d U) (pairT A i)) ≐
      variableCell d U A i u := by
  ipra_eval [variableCellBody,subst_variableCell]

def rationalFormRowBody : PTm 2 :=
  let a := fstT (var 1)
  sum variableCellBody (sndT a) (pairT a (pairT (sndT (var 1)) (var 0)))

def rationalFormRow (d U A : PTm n) :=
  sequence rationalFormRowBody (wordLength d U) (pairT (pairT d U) A)
ipra_subst rationalFormRow [subst_sequence,subst_wordLength]

theorem rational_form_row_at (d U A i : PTm n) (hi : Γ ⊢[PRAAx] lt i (wordLength d U)) :
    Γ ⊢[PRAAx] entry (rationalFormRow d U A) i ≐
      sum variableCellBody U (pairT (pairT d U) (pairT A i)) := by
  refine (sequence_decode rationalFormRowBody hi).eqTrans ?_
  ipra_eval [rationalFormRowBody,subst_sum]

variable [Coefficients] [ModularCoefficients]

theorem scaled_variable_cell (p k F R S X d U A B i u : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hq : Γ ⊢[PRAAx] le two (pw p k)) (hF : Γ ⊢[PRAAx] le one F)
    (hR : Γ ⊢[PRAAx] lt R (pw (pw p k) F))
    (hu : Γ ⊢[PRAAx] coeffUnit (pw p k) F zero zero ≐ coeffUnit (pw p k) F R S)
    (ha : Γ ⊢[PRAAx] uniformPrefix p k F R S X zero U A B)
    (hi : Γ ⊢[PRAAx] lt i (wordLength d U)) (hj : Γ ⊢[PRAAx] lt u U) :
    let q := pw p k
    Γ ⊢[PRAAx] scaledEntry p k F R S X zero (variableCell d U A i u)
      (coeffMul q F R S (entry B u) (entry (packedVariable q F d U u) i)) := by
  intro q
  unfold variableCell packedVariable
  ipra_cases (eq_or_ne (wordIndex d U (pw (succ d) u) one) i) as [e,miss]
    with [hp,hq,hF,hR,hu,ha,hi,hj]
  · have h := uniform_prefix_at ha hj
    refine scaled_entry_congr (select_one _ _ _ (eqb_of_eq e)) (Prf.eqTrans
      (mul_pair_congr _ _ _ _ h.andE₂ ((jet_monomial_hit _ _ _ _ _ _ hi e).eqTrans hu)) ?_)
      (.andI h.andE₁ (.eqRefl _))
    have unit := coeff_power_zero (Γ := (wordIndex d U (pw (succ d) u) one ≐ i) :: Γ) q F R S X
    refine (coeff_scalar_left _ _ _ _ _ _ _ (le_trans Common.one_le_two hq)).eqTrans ?_
    exact scalar_right_congr _ _ _ ((mul_pair_congr _ _ _ _ unit (.eqRefl _)).eqTrans
      ((unit_square _ _ _ _ hq hF hR).eqTrans unit.eqSymm))
  · have z := scaled_rational_zero p k F R S X zero hp
    exact scaled_entry_congr (select_zero _ _ _ (eqb_of_ne miss))
      ((mul_pair_congr _ _ _ _ (.eqRefl _) (jet_monomial_miss _ _ _ _ _ _ hi miss)).eqTrans
        (empty_product _ _ _ _ _)) (.andI z.andE₁ z.andE₂.eqSymm)

theorem uniform_form_row_at (p k F R S X d U A B i : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hq : Γ ⊢[PRAAx] le two (pw p k)) (hF : Γ ⊢[PRAAx] le one F)
    (hR : Γ ⊢[PRAAx] lt R (pw (pw p k) F))
    (hu : Γ ⊢[PRAAx] coeffUnit (pw p k) F zero zero ≐ coeffUnit (pw p k) F R S)
    (ha : Γ ⊢[PRAAx] uniformPrefix p k F R S X zero U A B)
    (hi : Γ ⊢[PRAAx] lt i (wordLength d U)) :
    let q := pw p k
    let N := wordLength d U
    Γ ⊢[PRAAx] scaledEntry p k F R S X zero (entry (rationalFormRow d U A) i)
      (entry (linearForm q F R S N U B (variableTable q F d U)) i) := by
  intro q N
  refine scaled_entry_congr (rational_form_row_at _ _ _ _ hi) (jet_sum_at formBody _ _ _ _ _ _ hi) ?_
  refine scaled_rational_sum variableCellBody (jetSlice formBody) p k F R S X zero U
    (pairT (pairT d U) (pairT A i)) (pairT i (formData q F R S N B (variableTable q F d U))) hp ?_
  unfold q N
  ipra_enter [hj] with [hp,hq,hF,hR,hu,ha,hi] using [subst_prime,subst_uniformPrefix,subst_coeffUnit,
    subst_scaledEntry,subst_formData,subst_wordLength,subst_variableTable,pw]
  ipra_scope u sh Δ shifting [p,k,F,d,U]
  refine scaled_entry_congr (variable_cell_at _ _ _ _ _)
    ((jet_slice_at formBody _ _ _).eqTrans ((entry_congr (form_at _ _ _ _ _ _ _ _) (.eqRefl _)).eqTrans
      (jet_act_at _ _ _ _ _ _ _ _ hi))) ?_
  ipra_rw [variable_at (pw p' k') F' d' U' u hj] using [subst_scaledEntry,subst_coeffMul,subst_entry]
  exact scaled_variable_cell _ _ _ _ _ _ _ _ _ _ _ _ hp hq hF hR hu ha hi hj

theorem uniform_form_row (p k F R S X d U A B : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hq : Γ ⊢[PRAAx] le two (pw p k)) (hF : Γ ⊢[PRAAx] le one F)
    (hR : Γ ⊢[PRAAx] lt R (pw (pw p k) F))
    (hu : Γ ⊢[PRAAx] coeffUnit (pw p k) F zero zero ≐ coeffUnit (pw p k) F R S)
    (ha : Γ ⊢[PRAAx] uniformPrefix p k F R S X zero U A B) :
    let q := pw p k
    Γ ⊢[PRAAx] uniformPrefix p k F R S X zero (wordLength d U) (rationalFormRow d U A)
      (linearForm q F R S (wordLength d U) U B (variableTable q F d U)) := by
  dsimp only [uniformPrefix]
  ipra_enter [hi] with [hp,hq,hF,hR,hu,ha] using [subst_prime,subst_uniformPrefix,subst_coeffUnit,
    subst_scaledEntry,subst_rationalFormRow,subst_linearForm,subst_wordLength,subst_variableTable,subst_entry,pw]
  exact uniform_form_row_at _ _ _ _ _ _ _ _ _ _ _ hp hq hF hR hu ha hi

#print axioms uniform_form_row_at
#print axioms uniform_form_row
#print axioms variable_cell_at
#print axioms rational_form_row_at
#print axioms scaled_variable_cell

end LeanProofs.IPRA.Algebra.FiniteSeries
