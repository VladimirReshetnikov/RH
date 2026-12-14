import IPRADerivations.Algebra.DividedPowers.TableProduct
import IPRADerivations.Algebra.FiniteSeries.BinomialMap

/-! # Change of coefficients for a product of derivative tables

Applying the map to the two factors before computing a row
of the product requires only the entries through that row. -/

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.DividedPowers

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.Foundations.SequenceComposition (sequence_eq_of_entries)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem mapped_table_read (f : PTm 2) (N x A m : PTm n) (hm : Γ ⊢[PRAAx] lt m N) :
    Γ ⊢[PRAAx] Fm.all (le (var 0) (Syn.shift m) ⟶
      inst2 f (inst2 jetEntry (var 0) (Syn.shift A)) (Syn.shift x) ≐
        inst2 jetEntry (var 0) (Syn.shift (jetMap f N x A))) := by
  ipra_enter [hi] with [hm] using [subst_jetMap]
  exact (congrInst2 f (jet_entry _ _) (.eqRefl _)).eqTrans
    ((jet_map_at f _ _ _ _ (lt_of_le_of_lt hi hm)).eqSymm.eqTrans (jet_entry _ _).eqSymm)

variable [Coefficients] [ModularCoefficients]

theorem jet_map_table_mul (f : PTm 2) (Q D R S q J r s x N A B : PTm n)
    (hQ : Γ ⊢[PRAAx] le one Q) (hq : Γ ⊢[PRAAx] le one q)
    (hom : Γ ⊢[PRAAx] coeffHom f Q D R S q J r s x) :
    Γ ⊢[PRAAx] jetMap f N x (tableMul Q D R S N A B) ≐
      tableMul q J r s N (jetMap f N x A) (jetMap f N x B) := by
  refine sequence_eq_of_entries _ _ _ _ _ ?_
  ipra_enter [hi] with [hQ,hq,hom] using [subst_coeffHom,subst_tableMul,subst_jetMap]
  refine (jet_map_at f _ _ _ _ hi).eqTrans (Prf.eqTrans ?_ (table_mul_at _ _ _ _ _ _ _ _ hi).eqSymm)
  refine (congrInst2 f (table_mul_at _ _ _ _ _ _ _ _ hi) (.eqRefl _)).eqTrans ?_
  exact coeff_map_binomial_of_hom f _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hQ hq hom
    (mapped_table_read f _ _ _ _ hi) (mapped_table_read f _ _ _ _ hi)

#print axioms mapped_table_read
#print axioms jet_map_table_mul

end LeanProofs.IPRA.Algebra.DividedPowers
