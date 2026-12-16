import IPRADerivations.Algebra.DividedPowers.KummerLadderTopFacts
import IPRADerivations.Algebra.FiniteSeries.CoefficientSubtraction
import IPRADerivations.Algebra.FiniteSeries.PrimeSquareVanishing
import IPRADerivations.Algebra.FiniteSeries.ScalarProductSum
import IPRADerivations.Foundations.SequencePrefix

/-! # Rows from a power of the indeterminate

If `T^m · (A − B) = 0` in the jet ring for jets `A`, `B` fixed by the unit, then the
rows of `A` and `B` below `N − m` agree (`torsion_rows`): row `i + m` of the product
is the unit times row `i` of the difference. This turns the invariant of the Kummer
ladder, which holds up to `T^(2K)`, into the agreement of rows that the consumer of
the degree-`p²` model reads. -/

set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.DividedPowers.OrdinaryRing

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open LeanProofs.IPRA.Foundations.SequencePrefix (sameThrough subst_sameThrough)
open Coefficients TableRing

variable [Coefficients] [ModularCoefficients] {n : ℕ} {Γ : List (Fm PTm n)}

/-- Coefficients fixed by the unit with `1·(A − B) = 0` are equal. -/
theorem coeff_eq_of_diff (q F R S A B : PTm n) (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F)
    (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hA : Γ ⊢[PRAAx] coeffMul q F R S (coeffUnit q F R S) A ≐ A)
    (hB : Γ ⊢[PRAAx] coeffMul q F R S (coeffUnit q F R S) B ≐ B)
    (h : Γ ⊢[PRAAx] coeffMul q F R S (coeffUnit q F R S) (coeffAdd q F A (coeffScale q F (pred q) B)) ≐
      coeffZero q F) : Γ ⊢[PRAAx] A ≐ B := by
  have q1 := le_trans Common.one_le_two hq
  have e1 : Γ ⊢[PRAAx] coeffAdd q F A (coeffScale q F (pred q) B) ≐ coeffZero q F :=
    (sum_congr _ _ hA.eqSymm ((scalar_right_congr _ _ _ hB.eqSymm).eqTrans
      (coeff_scalar_right _ _ _ _ _ _ _ q1 hF).eqSymm)).eqTrans ((mul_add_vec _ _ _ _ _ _ _ q1).eqSymm.eqTrans h)
  have sA := scale_one_of_fixed q F R S A q1 hA
  have sB := scale_one_of_fixed q F R S B q1 hB
  have sB' : Γ ⊢[PRAAx] coeffScale q F one (coeffScale q F (pred q) B) ≐ coeffScale q F (pred q) B :=
    (scale_mul _ _ _ _ _ q1).eqTrans (by ipra_rw [show Γ ⊢[PRAAx] one * pred q ≐ pred q by ipra_ring]
      using [subst_coeffScale])
  have mv := coeff_sub_of_add q F A _ _ q1 sA sB' e1
  have e2 : Γ ⊢[PRAAx] coeffScale q F (rem (pred q * pred q) q) B ≐ coeffScale q F one B := by
    ipra_rw [Cleared.pred_square_rem q hq] using [subst_coeffScale]
  exact mv.eqTrans ((zero_scalar _ _ _ _ q1).eqTrans ((scale_mul _ _ _ _ _ q1).eqTrans
    ((coeff_scale_rem _ _ _ _ q1).eqTrans (e2.eqTrans sB))))

/-- One row: if `T^m · (A − B)` reduces to zero, rows `i` of `A` and `B` agree for `i + m < N`. -/
theorem torsion_row (q F R S N A B m i : PTm n) (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F)
    (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (fixA : Γ ⊢[PRAAx] jetAct q F R S N (coeffUnit q F R S) A ≐ A)
    (fixB : Γ ⊢[PRAAx] jetAct q F R S N (coeffUnit q F R S) B ≐ B)
    (fW : Γ ⊢[PRAAx] jetAct q F R S N (coeffUnit q F R S)
        (jetMul q F R S N (jetAdd q F N A (jetScale q F N (pred q) B)) (jetMonomial q F N m (coeffUnit q F R S))) ≐
      jetAct q F R S N (coeffUnit q F R S) (jetZero q F N))
    (him : Γ ⊢[PRAAx] lt (i + m) N) : Γ ⊢[PRAAx] entry A i ≐ entry B i := by
  have q1 := le_trans Common.one_le_two hq
  have hiN : Γ ⊢[PRAAx] lt i N := lt_of_le_of_lt (le_add_right i m) him
  have back : Γ ⊢[PRAAx] monus (i + m) m ≐ i := (congrMonus (add_comm i m) (.eqRefl m)).eqTrans (add_monus' i m)
  have row := entry_congr fW (.eqRefl (i + m))
  let u := coeffUnit q F R S
  let Z := jetAdd q F N A (jetScale q F N (pred q) B)
  have left : Γ ⊢[PRAAx] entry (jetAct q F R S N u (jetMul q F R S N Z (jetMonomial q F N m u))) (i + m) ≐
      coeffMul q F R S u (coeffMul q F R S u (coeffAdd q F (entry A i) (coeffScale q F (pred q) (entry B i)))) :=
    (jet_act_at q F R S N u _ (i + m) him).eqTrans (mul_pair_congr q F R S (.eqRefl u)
      ((jet_mul_monomial_at q F R S N Z m u (i + m) q1 hF him (le_add_left m i)).eqTrans
        (mul_pair_congr q F R S (.eqRefl u) ((entry_congr (.eqRefl Z) back).eqTrans
          ((jet_add_at q F N A _ i hiN).eqTrans (sum_congr q F (.eqRefl _) (jet_scale_at q F N (pred q) B i hiN)))))))
  have right : Γ ⊢[PRAAx] entry (jetAct q F R S N u (jetZero q F N)) (i + m) ≐ coeffZero q F :=
    (jet_act_at q F R S N u _ (i + m) him).eqTrans ((mul_pair_congr q F R S (.eqRefl u)
      (jet_zero_at q F N (i + m) him)).eqTrans (empty_product q F R S u))
  have zero1 := left.eqSymm.eqTrans (row.eqTrans right)
  have zero2 : Γ ⊢[PRAAx] coeffMul q F R S (coeffUnit q F R S)
      (coeffAdd q F (entry A i) (coeffScale q F (pred q) (entry B i))) ≐ coeffZero q F :=
    (mul_pair_congr q F R S (unit_square q F R S hq hF hR).eqSymm (.eqRefl _)).eqTrans
      ((coeff_mul_assoc q F R S (coeffUnit q F R S) (coeffUnit q F R S) _ hq hF hR).eqTrans zero1)
  have hAi := (jet_act_at _ _ _ _ _ _ _ _ hiN).eqSymm.eqTrans (entry_congr fixA (.eqRefl _))
  have hBi := (jet_act_at _ _ _ _ _ _ _ _ hiN).eqSymm.eqTrans (entry_congr fixB (.eqRefl _))
  exact coeff_eq_of_diff _ _ _ _ _ _ hq hF hR hAi hBi zero2

theorem torsion_rows_table (q F R S N A B m r : PTm n) (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F)
    (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (fixA : Γ ⊢[PRAAx] jetAct q F R S N (coeffUnit q F R S) A ≐ A)
    (fixB : Γ ⊢[PRAAx] jetAct q F R S N (coeffUnit q F R S) B ≐ B)
    (fW : Γ ⊢[PRAAx] jetAct q F R S N (coeffUnit q F R S)
        (jetMul q F R S N (jetAdd q F N A (jetScale q F N (pred q) B)) (jetMonomial q F N m (coeffUnit q F R S))) ≐
      jetAct q F R S N (coeffUnit q F R S) (jetZero q F N))
    (hr : Γ ⊢[PRAAx] lt (r + m) N) : Γ ⊢[PRAAx] sameThrough A B r := by
  unfold sameThrough
  ipra_enter [hi] with [fW,fixA,fixB,hr,hq,hF,hR] using [subst_jetAct,subst_coeffUnit,subst_jetMul,subst_jetAdd,
    subst_jetScale,subst_jetMonomial,subst_jetZero,subst_entry]
  ipra_scope i sh Δ shifting [q,F,R,S,N,A,B,m,r]
  exact torsion_row _ _ _ _ _ _ _ _ _ hq hF hR fixA fixB fW
    (lt_of_le_of_lt (Common.add_le_add hi (le_refl _)) hr)

/-- `T^m · (A − B) = 0` in the jet ring gives the rows below `N − m`. -/
theorem torsion_rows (c : TableContext Γ) (A B m r : PTm n)
    (fixA : Γ ⊢[PRAAx] jetAct c.q c.F c.R c.S c.N (coeffUnit c.q c.F c.R c.S) A ≐ A)
    (fixB : Γ ⊢[PRAAx] jetAct c.q c.F c.R c.S c.N (coeffUnit c.q c.F c.R c.S) B ≐ B)
    (h : ofJet c (jetMonomial c.q c.F c.N m (coeffUnit c.q c.F c.R c.S)) * (ofJet c A - ofJet c B) = 0)
    (hr : Γ ⊢[PRAAx] lt (r + m) c.N) : Γ ⊢[PRAAx] sameThrough A B r := by
  refine torsion_rows_table c.q c.F c.R c.S c.N A B m r c.hq c.hF c.hR fixA fixB ?_ hr
  refine (of_jet_eq c).1 ?_
  rw [of_jet_mul, of_jet_add, of_jet_neg, of_jet_zero, ← sub_eq_add_neg, _root_.mul_comm]
  exact h

#print axioms coeff_eq_of_diff
#print axioms torsion_row
#print axioms torsion_rows

end LeanProofs.IPRA.Algebra.DividedPowers.OrdinaryRing
