import IPRADerivations.Algebra.DividedPowers.TableConstantSub
import IPRADerivations.Algebra.FiniteSeries.CoefficientPowers

/-! # The parallelogram law for a rescaled quadratic term

Work in constant tables of length one. Each rescaled coefficient
is a product with a power, so the unit fixes both sides even for
unreduced inputs. Reading the constant term therefore returns an
equality of the actual coefficient codes. -/

set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.DividedPowers

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.Foundations.MasterCertificate (entry sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open Coefficients

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

namespace TableRing

variable (c : TableContext Γ)

theorem of_table_const_exact {a b : PTm n} (hn : Γ ⊢[PRAAx] le one c.N)
    (ha : Γ ⊢[PRAAx] coeffMul c.q c.F c.R c.S (coeffUnit c.q c.F c.R c.S) a ≐ a)
    (hb : Γ ⊢[PRAAx] coeffMul c.q c.F c.R c.S (coeffUnit c.q c.F c.R c.S) b ≐ b)
    (eq : ofTable c (jetConst c.q c.F c.N a) = ofTable c (jetConst c.q c.F c.N b)) :
    Γ ⊢[PRAAx] a ≐ b := by
  have read (x : PTm n) : Γ ⊢[PRAAx] entry (reduceTable c (jetConst c.q c.F c.N x)) zero ≐
      coeffMul c.q c.F c.R c.S (coeffUnit c.q c.F c.R c.S) x := by
    refine (jet_act_at _ _ _ _ _ _ _ zero hn).eqTrans ?_
    exact mul_pair_congr _ _ _ _ (.eqRefl _)
      ((sequence_decode constantBody (i := zero) hn).eqTrans (constant_zero _ _ _))
  refine ((read a).eqTrans ha).eqSymm.eqTrans ?_
  exact (entry_congr ((of_table_eq c).1 eq) (.eqRefl zero)).eqTrans ((read b).eqTrans hb)

variable [ModularCoefficients]

theorem of_table_const_mul (a b : PTm n) :
    ofTable c (jetConst c.q c.F c.N (coeffMul c.q c.F c.R c.S a b)) =
      ofTable c (jetConst c.q c.F c.N a) * ofTable c (jetConst c.q c.F c.N b) := by
  have e := of_table_congr c (jet_act_pair c.q c.F c.R c.S c.N a b
    (jetUnit c.q c.F c.R c.S c.N) c.hq c.hF c.hR)
  simp only [of_table_act, of_table_one, _root_.mul_one] at e
  exact e.symm

theorem of_table_const_square (a : PTm n) :
    ofTable c (jetConst c.q c.F c.N (coeffPower c.q c.F c.R c.S a two)) =
      ofTable c (jetConst c.q c.F c.N a) ^ 2 := by
  let mul := coeffMul c.q c.F c.R c.S
  have expand : Γ ⊢[PRAAx] jetConst c.q c.F c.N (coeffPower c.q c.F c.R c.S a (succ (succ zero))) ≐
      jetConst c.q c.F c.N (mul (mul (coeffUnit c.q c.F c.R c.S) a) a) := by
    dsimp only [mul]
    ipra_rw [coeff_power_succ, coeff_power_succ, coeff_power_zero] using [subst_jetConst,subst_coeffMul]
  refine (of_table_congr c expand).trans ?_
  dsimp only [mul]
  rw [of_table_const_mul, of_table_const_mul, show jetConst c.q c.F c.N (coeffUnit c.q c.F c.R c.S) =
    jetUnit c.q c.F c.R c.S c.N from rfl, of_table_one, _root_.one_mul, sq]

#print axioms of_table_const_exact
#print axioms of_table_const_mul
#print axioms of_table_const_square

end TableRing

namespace OrdinaryRing

open TableRing
variable [ModularCoefficients]

theorem quadratic_parallelogram (q F R S h r s : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F)) :
    let add := coeffAdd q F
    let Q := fun z => coeffMul q F R S (coeffPower q F R S z two) h
    Γ ⊢[PRAAx] add (Q (add r s)) (Q (add r (coeffScale q F (pred q) s))) ≐
      add (add (Q r) (Q r)) (add (Q s) (Q s)) := by
  intro add Q
  let c : TableContext Γ := ⟨q, F, R, S, one, hq, hF, hR⟩
  let unit := coeffMul q F R S (coeffUnit q F R S)
  have fixed (z : PTm n) : Γ ⊢[PRAAx] unit (Q z) ≐ Q z :=
    (coeff_mul_assoc _ _ _ _ _ _ _ hq hF hR).eqSymm.eqTrans
      (mul_pair_congr _ _ _ _ (coeff_power_unit _ _ _ _ _ _ hq hF hR) (.eqRefl _))
  have sum {a b : PTm n} (ha : Γ ⊢[PRAAx] unit a ≐ a) (hb : Γ ⊢[PRAAx] unit b ≐ b) :
      Γ ⊢[PRAAx] unit (add a b) ≐ add a b :=
    (mul_add_vec _ _ _ _ _ _ _ (table_modulus_pos c)).eqTrans (sum_congr _ _ ha hb)
  refine of_table_const_exact c (le_refl one) (sum (fixed _) (fixed _))
    (sum (sum (fixed _) (fixed _)) (sum (fixed _) (fixed _))) ?_
  dsimp only [add,Q]
  repeat first
    | rw [of_table_const_add c]
    | rw [of_table_const_mul c]
    | rw [of_table_const_square c]
    | rw [of_table_const_neg c]
  ring

#print axioms quadratic_parallelogram

end OrdinaryRing

end LeanProofs.IPRA.Algebra.DividedPowers
