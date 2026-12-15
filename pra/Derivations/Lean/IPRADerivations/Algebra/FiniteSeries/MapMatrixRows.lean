import IPRADerivations.Algebra.FiniteSeries.MatrixForms
import IPRADerivations.Algebra.FiniteSeries.MapLinearForm

/-! # Linear forms in packed variables under change of coefficients

The packed variables use the unit of the default presentation. Each
algebra need only have the same unit as its own default presentation. -/

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients
open LeanProofs.IPRA.Foundations.KroneckerDegrees (letterIndex)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

theorem packed_variable_of_unit (p I R S d L u : PTm n)
    (hu : Γ ⊢[PRAAx] coeffUnit p I zero zero ≐ coeffUnit p I R S) :
    Γ ⊢[PRAAx] packedVariable p I d L u ≐ jetMonomial p I (wordLength d L)
      (wordIndex d L (pw (succ d) u) one) (coeffUnit p I R S) :=
  jet_monomial_congr _ _ _ (.eqRefl _) hu

theorem packed_pair_of_unit (p I R S d L u v k : PTm n) (hp : Γ ⊢[PRAAx] le two p)
    (hI : Γ ⊢[PRAAx] le one I) (hR : Γ ⊢[PRAAx] lt R (pw p I))
    (hu : Γ ⊢[PRAAx] coeffUnit p I zero zero ≐ coeffUnit p I R S) :
    let N := wordLength d L
    Γ ⊢[PRAAx] jetMul p I R S N (jetPower p I R S N (packedVariable p I d L u) k)
      (packedVariable p I d L v) ≐ jetMul p I zero zero N
      (jetPower p I zero zero N (packedVariable p I d L u) k) (packedVariable p I d L v) := by
  have pos := le_trans Common.one_le_two hp
  refine Prf.eqTrans ?_ (packed_variable_pair p I d L u v k hp hI).eqSymm
  ipra_rw [packed_variable_of_unit p I R S d L u hu,packed_variable_of_unit p I R S d L v hu]
    using [subst_jetPower,subst_jetMul]
  refine (jet_mul_congr _ _ _ _ _ (jet_monomial_power _ _ _ _ _ _ _ _ pos) (.eqRefl _)).eqTrans ?_
  refine (jet_monomial_mul _ _ _ _ _ _ _ _ _ pos).eqTrans (jet_monomial_congr _ _ _ ?_ ?_)
  · unfold wordIndex letterIndex
    ipra_ring
  · exact (mul_pair_congr _ _ _ _ (coeff_unit_power p I R S k hp hI hR) (.eqRefl _)).eqTrans
      ((unit_square p I R S hp hI hR).eqTrans hu.eqSymm)

theorem map_matrix_rows (f : PTm 2) (q F R S p J r t x d L P M h j : PTm n)
    (srcUnit : Γ ⊢[PRAAx] coeffUnit q F zero zero ≐ coeffUnit q F R S)
    (dstUnit : Γ ⊢[PRAAx] coeffUnit p J zero zero ≐ coeffUnit p J r t)
    (hom : Γ ⊢[PRAAx] coeffHom f q F R S p J r t x)
    (row : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift L) ⟶
      inst2 f (entry (Syn.shift (entry P h)) (var 0)) (Syn.shift x) ≐
        entry (Syn.shift (entry M j)) (var 0))) :
    Γ ⊢[PRAAx] jetMap f (wordLength d L) x (networkForm q F R S d L P h) ≐
      networkForm p J r t d L M j := by
  refine map_linear_form f _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hom row ?_
  ipra_enter [hu] with [srcUnit,dstUnit,hom] using
    [subst_coeffHom,subst_variableTable,subst_wordLength,subst_jetMap,subst_coeffUnit]
  ipra_scope u sh Δ shifting [q,F,R,S,p,J,r,t,d,L]
  have src := (variable_at q' F' d' L' u hu).eqTrans
    (packed_variable_of_unit _ _ R' S' _ _ _ srcUnit)
  have dst := (variable_at p' J' d' L' u hu).eqTrans
    (packed_variable_of_unit _ _ r' t' _ _ _ dstUnit)
  refine (jet_map_congr f _ _ src).eqTrans (Prf.eqTrans ?_ dst.eqSymm)
  exact (jet_map_monomial f _ _ _ _ _ _ _ _ _ _ _ _ hom).eqTrans
    (jet_monomial_congr _ _ _ (.eqRefl _) hom.andE₂.andE₁)

#print axioms packed_variable_of_unit
#print axioms packed_pair_of_unit
#print axioms map_matrix_rows

end LeanProofs.IPRA.Algebra.FiniteSeries
