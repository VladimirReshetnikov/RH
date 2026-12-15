import IPRADerivations.Foundations.KroneckerLetters
import IPRADerivations.Algebra.FiniteSeries.HomogeneousForms
import IPRADerivations.Algebra.FiniteSeries.Indeterminate
import IPRADerivations.Algebra.FiniteSeries.MonomialProduct
import IPRADerivations.Algebra.FiniteSeries.LinearOrder

/-! # Matrix rows as homogeneous linear forms on packed variables

Use the same table of variables for all rows. The support and order
rules hold without a lower bound on the truncation degree. -/

set_option autoImplicit false
set_option maxHeartbeats 1900000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients
open LeanProofs.IPRA.Foundations.MasterCertificate (sequence subst_sequence sequence_decode entry subst_entry)
open LeanProofs.IPRA.Foundations.KroneckerDegrees (letterIndex word_letter)

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

def packedVariable (p I d L u : PTm n) :=
  jetMonomial p I (wordLength d L) (wordIndex d L (pw (succ d) u) one)
    (coeffUnit p I zero zero)
omit [Coefficients] in
ipra_subst packedVariable [subst_jetMonomial,subst_wordLength,subst_wordIndex,pw,subst_coeffUnit]

theorem packed_variable_pair (p I d L u v k : PTm n)
    (hp : Γ ⊢[PRAAx] le two p) (hI : Γ ⊢[PRAAx] le one I) :
    let N := wordLength d L
    Γ ⊢[PRAAx] jetMul p I zero zero N (jetPower p I zero zero N (packedVariable p I d L u) k)
      (packedVariable p I d L v) ≐ jetMonomial p I N
      (wordIndex d L (letterIndex d u v k) (k+one)) (coeffUnit p I zero zero) := by
  have pos := le_trans Common.one_le_two hp
  have hR := pw_one_le pos I
  unfold packedVariable
  refine (jet_mul_congr _ _ _ _ _ (jet_monomial_power _ _ _ _ _ _ _ _ pos) (.eqRefl _)).eqTrans ?_
  refine (jet_monomial_mul _ _ _ _ _ _ _ _ _ pos).eqTrans (jet_monomial_congr _ _ _ ?_ ?_)
  · unfold wordIndex letterIndex
    ipra_ring
  · exact (mul_pair_congr _ _ _ _ (coeff_unit_power p I zero zero k hp hI hR) (.eqRefl _)).eqTrans
      (unit_square p I zero zero hp hI hR)

def variableBody : PTm 2 :=
  let x := fstT (var 1)
  let y := sndT (var 1)
  packedVariable (fstT x) (sndT x) (fstT y) (sndT y) (var 0)

def variableTable (p I d L : PTm n) :=
  sequence variableBody L (pairT (pairT p I) (pairT d L))
omit [Coefficients] in
ipra_subst variableTable [subst_sequence]

theorem variable_at (p I d L u : PTm n) (hu : Γ ⊢[PRAAx] lt u L) :
    Γ ⊢[PRAAx] entry (variableTable p I d L) u ≐ packedVariable p I d L u := by
  refine (sequence_decode variableBody hu).eqTrans ?_
  ipra_eval [variableBody,subst_packedVariable]

def networkForm (p I R S d L M h : PTm n) :=
  linearForm p I R S (wordLength d L) L (entry M h) (variableTable p I d L)
omit [Coefficients] in
ipra_subst networkForm [subst_linearForm,subst_wordLength,subst_variableTable,subst_entry]

theorem packed_variable_support (p I d L u : PTm n) (hu : Γ ⊢[PRAAx] lt u L) :
    Γ ⊢[PRAAx] jetSupport wordMask (pairT d L) p I (wordLength d L)
      (packedVariable p I d L u) := by
  unfold packedVariable
  exact word_monomial_support _ _ _ _ _ _ _
    (.impI (word_letter _ _ _ .hyp0 hu.wk))

theorem packed_variable_homogeneous (p I d L u : PTm n) (hu : Γ ⊢[PRAAx] lt u L) :
    Γ ⊢[PRAAx] wordHomogeneous p I d L one (packedVariable p I d L u) := by
  unfold packedVariable
  exact word_monomial_homogeneous _ _ _ _ _ _ _
    (.impI (word_letter _ _ _ .hyp0 hu.wk))

theorem network_form_support (p I R S d L M h : PTm n) :
    Γ ⊢[PRAAx] jetSupport wordMask (pairT d L) p I (wordLength d L)
      (networkForm p I R S d L M h) := by
  unfold networkForm
  refine linear_form_support _ _ _ _ _ _ _ _ _ _ ?_
  ipra_enter [hu] using [subst_wordLength,subst_variableTable]
  ipra_scope u sh Δ shifting [p,I,d,L]
  ipra_rw [variable_at p' I' d' L' u hu] using [subst_jetSupport]
  exact packed_variable_support _ _ _ _ _ hu

theorem network_form_homogeneous (p I R S d L M h : PTm n) :
    Γ ⊢[PRAAx] wordHomogeneous p I d L one (networkForm p I R S d L M h) := by
  unfold networkForm
  refine linear_form_homogeneous _ _ _ _ _ _ _ _ _ _ ?_
  ipra_enter [hu] using [subst_variableTable]
  ipra_scope u sh Δ shifting [p,I,d,L]
  ipra_rw [variable_at p' I' d' L' u hu] using [subst_wordHomogeneous]
  exact packed_variable_homogeneous _ _ _ _ _ hu

theorem network_form_vanish (p I R S d L M h : PTm n) :
    Γ ⊢[PRAAx] jetVanish p I (wordLength d L)
      (networkForm p I R S d L M h) (wordBlock d L) :=
  word_linear_vanish _ _ _ _ _ (network_form_homogeneous _ _ _ _ _ _ _ _)

#print axioms subst_packedVariable
#print axioms packed_variable_pair
#print axioms variable_at
#print axioms packed_variable_support
#print axioms packed_variable_homogeneous
#print axioms network_form_support
#print axioms network_form_homogeneous
#print axioms network_form_vanish

end LeanProofs.IPRA.Algebra.FiniteSeries
