import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderQuotientJetBound

/-! Compile the normalized rational quotient's Taylor table by retaining
its previous coefficients and calculating the next triangular row. -/

set_option autoImplicit false
set_option maxHeartbeats 750000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderComputedJet

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Analysis.Products (fact)
open LeanProofs.IPRA.Foundations.BoundedSyntax (BFm formula)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry sequence sequence_length sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition
  (length empty append empty_length append_length append_left append_right entry_congr subst_length subst_append)
open LeanProofs.IPRA.Foundations.MixedRadix (pos_of_lt)
open GaussianRationalHorner (qadd qmul subst_qmul)
open GaussianRationalMetric (qsub subst_qsub bounded qsub_canonical)
open GaussianRationalNaturalScale (natScale natScale_as_product)
open GaussianNamedNaturalScale (natural_point_bound)
open GaussianRationalReciprocal (qone reciprocal subst_reciprocal bound_congr bounded_product_one)
open GaussianRationalLowerBounds (lower subst_lower inverse_bound reciprocal_identity_of_lower)
open GaussianRationalSyntheticDivision (qadd_congr qmul_congr qsub_congr canonicalCoefficients subst_canonicalCoefficients)
open GaussianRationalLowCoefficientConvolution
  (exponentCoefficient exponent_inside subst_exponentCoefficient data subst_data product_exponent)
open GaussianRationalCoefficientRecursion (priorSum priorBody prior_at subst_priorSum)
open GaussianRationalPolynomialExponentialStability (exponent_congr)
open PrimeRemainderQuotientJetBound (quotientRecursion coefficientBounds quotient_coefficients_bounded productJet)
open GaussianRationalPolynomialProduct (product)
open GaussianFiniteLogarithmCoefficientRecursion (cauchy_to_prior)
open GaussianRationalPowerAlgebra (qmul_commutative swap_last)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private def single (u : PTm n) : PTm n := sequence (var 1) one u

ipra_subst single [LeanProofs.IPRA.Foundations.MasterCertificate.subst_sequence]

def next (P Q dP dQ V C j : PTm n) : PTm n :=
  qmul V (qsub (exponentCoefficient P dP j) (priorSum Q dQ C (pred j) j))

ipra_subst next [subst_exponentCoefficient,subst_priorSum]

private def step : PTm 7 :=
  append (single (next (var 2) (var 3) (var 4) (var (Fin.succ (4 : Fin 6)))
    (var (Fin.succ (Fin.succ (4 : Fin 5)))) (var 1) (var 0))) (var 1)
private def tableF : PR 6 := recDef (empty : PTm 5) step

def table (P Q dP dQ V j : PTm n) : PTm n := PTm.app tableF ![j,P,Q,dP,dQ,V]

ipra_subst table

private theorem table_zero (P Q dP dQ V : PTm n) : Γ ⊢[PRAAx] table P Q dP dQ V zero ≐ empty := by
  simpa only [table,tableF,empty,subst_pairT,PTm.subst_zero] using
    rec_zero_vecCons (Γ := Γ) (empty : PTm 5) step ![P,Q,dP,dQ,V]

private theorem table_succ (P Q dP dQ V j : PTm n) :
    let C := table P Q dP dQ V j
    Γ ⊢[PRAAx] table P Q dP dQ V (succ j) ≐ append (single (next P Q dP dQ V C j)) C := by
  simpa only [table,tableF,step,subst_append,subst_single,subst_next,Syn.subst_var,
    Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.cons_val_three,Matrix.cons_val_four,
    Matrix.cons_val_succ,Matrix.head_cons,Matrix.tail_cons] using
    rec_succ_vecCons (Γ := Γ) (empty : PTm 5) step j ![P,Q,dP,dQ,V]

private theorem single_length (u : PTm n) : Γ ⊢[PRAAx] length (single u) ≐ one := sequence_length _ _ _

private theorem single_value (u : PTm n) : Γ ⊢[PRAAx] entry (single u) zero ≐ u := by
  have e : Γ ⊢[PRAAx] entry (single u) zero ≐ inst2 (var 1) zero u :=
    sequence_decode _ (Common.one_le_succ zero)
  simpa only [inst2,Syn.subst_var,Matrix.cons_val_one,Matrix.cons_val_zero] using e

private def lengthLaw (P Q dP dQ V j : PTm n) : Fm PTm n := length (table P Q dP dQ V j) ≐ j

ipra_subst lengthLaw [subst_length,subst_table]

/-- The compiled table contains exactly the requested number of rows. -/
theorem table_length (P Q dP dQ V j : PTm n) : Γ ⊢[PRAAx] lengthLaw P Q dP dQ V j := by
  have all : Γ ⊢[PRAAx] .all (lengthLaw (Syn.shift P) (Syn.shift Q) (Syn.shift dP) (Syn.shift dQ) (Syn.shift V) (var 0)) := by
    ipra_qfind (trivial) [subst_lengthLaw]
    · exact (congrFst (table_zero P Q dP dQ V)).eqTrans empty_length
    · let p := Syn.shift P
      let q := Syn.shift Q
      let a := Syn.shift dP
      let b := Syn.shift dQ
      let v := Syn.shift V
      let i : PTm (n+1) := var 0
      let Δ := lengthLaw p q a b v i :: Γ.map Fm.shift
      let C := table p q a b v i
      let u := next p q a b v C i
      have old : Δ ⊢[PRAAx] length C ≐ i := Prf.hyp0
      exact (congrFst (table_succ p q a b v i)).eqTrans ((append_length (single u) C).eqTrans
        ((congrAdd (single_length u) old).eqTrans (by ipra_ring)))
  ipra_simpa_inst [subst_lengthLaw] using all.allE j

private theorem earlier_coefficient (C u j i : PTm n) (hC : Γ ⊢[PRAAx] length C ≐ j)
    (hi : Γ ⊢[PRAAx] lt i j) :
    Γ ⊢[PRAAx] exponentCoefficient (append (single u) C) j i ≐ exponentCoefficient C (pred j) i := by
  let r := pred j
  let z := monus r i
  have hJ : Γ ⊢[PRAAx] j ≐ succ r := pos_of_lt (le_trans (Common.one_le_succ i) hi)
  have hr : Γ ⊢[PRAAx] le i r := Order.le_of_lt_succ (lt_congr (.eqRefl _) hJ hi)
  have id : Γ ⊢[PRAAx] monus j i ≐ length (single u)+z :=
    (congrMonus hJ (.eqRefl _)).eqTrans ((Common.monus_succ_of_le hr).eqTrans
      ((by ipra_ring : Γ ⊢[PRAAx] succ z ≐ one+z).eqTrans (congrAdd (single_length u).eqSymm (.eqRefl _))))
  have hz : Γ ⊢[PRAAx] lt z (length C) :=
    lt_congr (.eqRefl _) (hJ.eqSymm.eqTrans hC.eqSymm) (Common.lt_succ_of_le (Common.monus_le_self _ _))
  exact (exponent_inside _ _ _ (le_of_lt hi)).eqTrans
    ((entry_congr (.eqRefl _) id).eqTrans ((append_right hz).eqTrans (exponent_inside _ _ _ hr).eqSymm))

private theorem newest_coefficient (C u j : PTm n) :
    Γ ⊢[PRAAx] exponentCoefficient (append (single u) C) j j ≐ u := by
  have z : Γ ⊢[PRAAx] lt zero (length (single u)) := lt_congr (.eqRefl _) (single_length u).eqSymm (le_refl one)
  exact (exponent_inside _ _ _ (le_refl j)).eqTrans
    ((entry_congr (.eqRefl _) (monus_self j)).eqTrans ((append_left z).eqTrans (single_value u)))

private theorem subst_predTerm {m : ℕ} (σ : Fin n → PTm m) (t : PTm n) :
    Syn.subst σ (pred t) = pred (Syn.subst σ t) := by
  simp only [pred,ConciseIPRA.PTm.subst_app]
  congr 1
  funext i
  fin_cases i; rfl

private theorem shift_predTerm (t : PTm n) : Syn.shift (pred t) = pred (Syn.shift t) :=
  subst_predTerm _ t

private theorem shift_table (P Q dP dQ V j : PTm n) :
    Syn.shift (table P Q dP dQ V j) = table (Syn.shift P) (Syn.shift Q)
      (Syn.shift dP) (Syn.shift dQ) (Syn.shift V) (Syn.shift j) := subst_table _ _ _ _ _ _ _

private theorem prior_unchanged (Q C dQ u j i : PTm n) (hC : Γ ⊢[PRAAx] length C ≐ j)
    (hi : Γ ⊢[PRAAx] le i j) :
    Γ ⊢[PRAAx] priorSum Q dQ (append (single u) C) j i ≐ priorSum Q dQ C (pred j) i := by
  refine GaussianRationalFiniteSum.sum_congr_bounded priorBody priorBody i
    (data Q (append (single u) C) dQ j i) (data Q C dQ (pred j) i) (.allI (.impI ?_))
  let sh (t : PTm n) := Syn.shift t
  let k : PTm (n+1) := var 0
  let Δ := lt k (sh i) :: Γ.map Fm.shift
  have hl : Δ ⊢[PRAAx] length (sh C) ≐ sh j := by
    simpa only [Δ,sh,Fm.shift,Syn.shift,Fm.subst_eq,subst_length] using hC.shift.wk
  have before : Δ ⊢[PRAAx] lt k (sh j) := lt_of_lt_of_le Prf.hyp0 (Order.shift_le hi).wk
  have core := earlier_coefficient (sh C) (sh u) (sh j) k hl before
  have l := prior_at (Γ := Δ) (sh Q) (sh dQ) (append (single (sh u)) (sh C)) (sh j) (sh i) k
  have r := prior_at (Γ := Δ) (sh Q) (sh dQ) (sh C) (pred (sh j)) (sh i) k
  simpa only [Δ,sh,k,Syn.shift,subst_data,subst_append,subst_single,subst_predTerm] using
    (l.eqTrans ((qmul_congr core (.eqRefl _)).eqTrans r.eqSymm))

private def rowEquation (P Q C dP dQ dH V i : PTm n) : Fm PTm n :=
  exponentCoefficient C dH i ≐ qmul V (qsub (exponentCoefficient P dP i) (priorSum Q dQ C dH i))

ipra_subst rowEquation [subst_exponentCoefficient,subst_priorSum]

private def tableRecursion (P Q dP dQ V j : PTm n) : Fm PTm n :=
  let C := table P Q dP dQ V j
  .all (lt (var 0) (Syn.shift j) ⟶ rowEquation (Syn.shift P) (Syn.shift Q) (Syn.shift C)
    (Syn.shift dP) (Syn.shift dQ) (Syn.shift (pred j)) (Syn.shift V) (var 0))

private def tableRecursionSyntax (P Q dP dQ V j : PTm n) : BFm n :=
  let s (x : PTm n) := Syn.shift x
  let C := s (table P Q dP dQ V j)
  let i : PTm (n+1) := var 0
  let d := s (pred j)
  .all j (.eq (exponentCoefficient C d i)
    (qmul (s V) (qsub (exponentCoefficient (s P) (s dP) i) (priorSum (s Q) (s dQ) C d i))))

ipra_subst tableRecursion [Syn.subst_shift,Syn.shift_subst,shift_table,shift_predTerm,subst_predTerm]

private theorem recursion_formula (P Q dP dQ V j : PTm n) :
    formula (tableRecursionSyntax P Q dP dQ V j) = tableRecursion P Q dP dQ V j := rfl

private theorem at_row (P Q dP dQ V j i : PTm n) (h : Γ ⊢[PRAAx] tableRecursion P Q dP dQ V j)
    (hi : Γ ⊢[PRAAx] lt i j) :
    Γ ⊢[PRAAx] rowEquation P Q (table P Q dP dQ V j) dP dQ (pred j) V i := by
  have r : Γ ⊢[PRAAx] lt i j ⟶ rowEquation P Q (table P Q dP dQ V j) dP dQ (pred j) V i := by
    simpa only [tableRecursion,Fm.subst_imp,subst_lt,subst_rowEquation,Syn.subst_var,Syn.inst_zero,
      Syn.subst_inst_shift] using h.allE i
  exact .impE r hi

private theorem prepend_preserves (P Q C dP dQ V j i : PTm n) (hC : Γ ⊢[PRAAx] length C ≐ j)
    (hi : Γ ⊢[PRAAx] le i j) (old : Γ ⊢[PRAAx] lt i j ⟶ rowEquation P Q C dP dQ (pred j) V i) :
    let u := next P Q dP dQ V C j
    Γ ⊢[PRAAx] rowEquation P Q (append (single u) C) dP dQ j V i := by
  intro u
  have prior := prior_unchanged Q C dQ u j i hC hi
  refine .orE (lt_or_eq_of_le hi) ?_ ?_
  · have restore := (Prf.impE old.wk Prf.hyp0 : (lt i j :: Γ) ⊢[PRAAx] rowEquation P Q C dP dQ (pred j) V i)
    exact (earlier_coefficient C u j i hC.wk Prf.hyp0).eqTrans
      (restore.eqTrans (qmul_congr (.eqRefl _) (qsub_congr (.eqRefl _) prior.wk.eqSymm)))
  · let Δ := (i ≐ j) :: Γ
    have e : Δ ⊢[PRAAx] i ≐ j := Prf.hyp0
    have ec := exponent_congr (.eqRefl (append (single u) C)) (.eqRefl j) e
    have ep := exponent_congr (.eqRefl P) (.eqRefl dP) e
    have ei : Δ ⊢[PRAAx] priorSum Q dQ C (pred j) i ≐ priorSum Q dQ C (pred j) j := by
      ipra_congr (priorSum (var 0) (var 1) (var 2) (var 3) (var 4) : PTm 5) with
        [.eqRefl Q,.eqRefl dQ,.eqRefl C,.eqRefl (pred j),e] using [subst_priorSum]
    exact ec.eqTrans ((newest_coefficient C u j).eqTrans
      (qmul_congr (.eqRefl _) (qsub_congr ep.eqSymm (ei.eqSymm.eqTrans prior.wk.eqSymm))))

private theorem recursion_step_at (P Q dP dQ V j i : PTm n)
    (hi : Γ ⊢[PRAAx] le i j) (old : Γ ⊢[PRAAx] tableRecursion P Q dP dQ V j) :
    Γ ⊢[PRAAx] rowEquation P Q (table P Q dP dQ V (succ j)) dP dQ (pred (succ j)) V i := by
  let C := table P Q dP dQ V j
  let u := next P Q dP dQ V C j
  let J := table P Q dP dQ V (succ j)
  let D := append (single u) C
  have de : Γ ⊢[PRAAx] J ≐ D := table_succ P Q dP dQ V j
  have di := pred_succ (Γ := Γ) j
  have restored : Γ ⊢[PRAAx] rowEquation P Q D dP dQ j V i :=
    prepend_preserves P Q C dP dQ V j i (table_length P Q dP dQ V j) hi
      (.impI (at_row P Q dP dQ V j i old.wk Prf.hyp0))
  have prior : Γ ⊢[PRAAx] priorSum Q dQ D j i ≐ priorSum Q dQ J (pred (succ j)) i := by
    ipra_congr (priorSum (var 0) (var 1) (var 2) (var 3) (var 4) : PTm 5) with
      [.eqRefl Q,.eqRefl dQ,de.eqSymm,di.eqSymm,.eqRefl i] using [subst_priorSum]
  exact (exponent_congr de di (.eqRefl i)).eqTrans
    (Prf.eqTrans restored (qmul_congr (.eqRefl _) (qsub_congr (.eqRefl _) prior)))

private theorem recursion_step (P Q dP dQ V j : PTm n) (old : Γ ⊢[PRAAx] tableRecursion P Q dP dQ V j) :
    Γ ⊢[PRAAx] tableRecursion P Q dP dQ V (succ j) := by
  refine .allI ?_
  rw [show Syn.shift (succ j) = succ (Syn.shift j) by simp [Syn.shift]]
  refine .impI ?_
  let sh (x : PTm n) := Syn.shift x
  let i : PTm (n+1) := var 0
  let Δ := lt i (succ (sh j)) :: Γ.map Fm.shift
  have earlier : Δ ⊢[PRAAx] tableRecursion (sh P) (sh Q) (sh dP) (sh dQ) (sh V) (sh j) := by
    simpa only [Δ,sh,Fm.shift,Syn.shift,subst_tableRecursion] using old.shift.wk
  have top : Δ ⊢[PRAAx] lt i (succ (sh j)) := Prf.hyp0
  simpa only [Δ,sh,i,Syn.shift,subst_table,subst_predTerm,PTm.subst_succ] using
    (recursion_step_at (sh P) (sh Q) (sh dP) (sh dQ) (sh V) (sh j) i (Order.le_of_lt_succ top) earlier)

/-- Every live row of the actual computed table satisfies the triangular
recurrence through its requested order. -/
theorem computed_recursion (P Q dP dQ V K : PTm n) :
    let H := table P Q dP dQ V (succ K)
    Γ ⊢[PRAAx] quotientRecursion P Q H dP dQ (pred (succ K)) V K := by
  let A := tableRecursionSyntax (Syn.shift P) (Syn.shift Q) (Syn.shift dP) (Syn.shift dQ) (Syn.shift V) (var 0)
  let Invariant := tableRecursion (Syn.shift P) (Syn.shift Q) (Syn.shift dP) (Syn.shift dQ) (Syn.shift V) (var 0)
  have f : formula A = Invariant := recursion_formula _ _ _ _ _ _
  have base : Γ ⊢[PRAAx] tableRecursion P Q dP dQ V zero := by
    refine .allI ?_
    rw [show Syn.shift (zero : PTm n) = zero by simp [Syn.shift]]
    exact .impI (lt_zero_absurd _ Prf.hyp0)
  have all : Γ ⊢[PRAAx] .all Invariant := by
    refine Foundations.BoundedSyntaxInduction.induction_of_formula A f ?_ ?_
    · simpa only [Invariant,subst_tableRecursion,Syn.subst_var,Syn.inst_zero,Syn.subst_inst_shift] using base
    · simpa only [Invariant,subst_tableRecursion,Syn.subst_var,Syn.repl_zero,subst_repl_shift] using
        (recursion_step (Γ := Invariant :: Γ.map Fm.shift) (Syn.shift P) (Syn.shift Q) (Syn.shift dP)
          (Syn.shift dQ) (Syn.shift V) (var 0) (Prf.hyp0 : Invariant :: Γ.map Fm.shift ⊢[PRAAx] Invariant))
  have r : Γ ⊢[PRAAx] tableRecursion P Q dP dQ V (succ K) := by
    simpa only [Invariant,subst_tableRecursion,Syn.subst_var,Syn.inst_zero,Syn.subst_inst_shift] using all.allE (succ K)
  simpa only [tableRecursion,rowEquation,quotientRecursion,Syn.shift,PTm.subst_succ] using r

/-- The computed quotient multiplies back to the original numerator at
all Taylor orders up to the cutoff. -/
theorem computed_product_jet (P Q dP dQ K D : PTm n)
    (hLen : Γ ⊢[PRAAx] length P ≐ succ dP) (hCan : Γ ⊢[PRAAx] canonicalCoefficients P)
    (hQ : Γ ⊢[PRAAx] le K dQ) (hD : Γ ⊢[PRAAx] le one D)
    (h₀ : Γ ⊢[PRAAx] lower (exponentCoefficient Q dQ zero) one D) :
    let V := reciprocal (exponentCoefficient Q dQ zero)
    let C := table P Q dP dQ V (succ K)
    Γ ⊢[PRAAx] productJet P Q C dP dQ (pred (succ K)) K := by
  intro V C
  have read := computed_recursion (Γ := Γ) P Q dP dQ V K
  refine .allI (.impI ?_)
  let sh (x : PTm n) := Syn.shift x
  let i : PTm (n+1) := var 0
  let Δ := lt i (succ (sh K)) :: Γ.map Fm.shift
  let d := sh (pred (succ K))
  let p := exponentCoefficient (sh P) (sh dP) i
  let q := exponentCoefficient (sh Q) (sh dQ) zero
  let c := exponentCoefficient (sh C) d i
  let A := priorSum (sh Q) (sh dQ) (sh C) d i
  let W := reciprocal q
  have gate : Δ ⊢[PRAAx] le i (sh K) := (succ_monus_succ _ _).eqSymm.eqTrans Prf.hyp0
  have id : Δ ⊢[PRAAx] d ≐ sh K := by
    simpa only [Δ,d,sh,Fm.shift,Syn.shift,Fm.subst_eq] using (pred_succ K : Γ ⊢[PRAAx] pred (succ K) ≐ K).shift.wk
  have hc : Δ ⊢[PRAAx] le i d := le_congr (.eqRefl _) id.eqSymm gate
  have hq : Δ ⊢[PRAAx] le i (sh dQ) := le_trans gate (Order.shift_le hQ).wk
  have margin : Δ ⊢[PRAAx] lower q one (sh D) := by
    simpa only [Δ,q,sh,Fm.shift,Syn.shift,subst_lower,subst_exponentCoefficient,one,PTm.subst_succ,PTm.subst_zero]
      using h₀.shift.wk
  have inv : Δ ⊢[PRAAx] qmul q W ≐ qone :=
    reciprocal_identity_of_lower q one (sh D) (le_refl one) (Order.shift_one_le hD).wk margin
  have row : Δ ⊢[PRAAx] c ≐ qmul W (qsub p A) := by
    have current := Prf.impE read.allOpen.wk (Prf.hyp0 : Δ ⊢[PRAAx] lt i (succ (sh K)))
    simpa only [Δ,c,W,q,p,A,d,i,sh,V,Syn.shift,subst_reciprocal,subst_exponentCoefficient,PTm.subst_zero] using current
  have recover : Δ ⊢[PRAAx] qmul c q ≐ qsub p A :=
    (qmul_congr row (.eqRefl _)).eqTrans ((swap_last W (qsub p A) q).eqTrans
      ((qmul_congr ((qmul_commutative W q).eqTrans inv) (.eqRefl _)).eqTrans
        (GaussianPolynomialDeterminantTerms.one_mul_canonical _ (qsub_canonical _ _))))
  have hLength : Δ ⊢[PRAAx] length (sh P) ≐ succ (sh dP) := by
    simpa only [Δ,sh,Fm.shift,Syn.shift,Fm.subst_eq,subst_length,PTm.subst_succ] using hLen.shift.wk
  have hCanonical : Δ ⊢[PRAAx] canonicalCoefficients (sh P) := by
    simpa only [Δ,sh,Fm.shift,Syn.shift,subst_canonicalCoefficients] using hCan.shift.wk
  have cp : Δ ⊢[PRAAx] GaussianRationalHorner.canonical p :=
    GaussianRationalPolynomialExponentialCoefficients.exponent_canonical _ _ _ hCanonical hLength
  have e₀ : Δ ⊢[PRAAx] exponentCoefficient (sh Q) (sh dQ) (monus i i) ≐ q :=
    exponent_congr (.eqRefl _) (.eqRefl _) (monus_self i)
  have split := (product_exponent (sh C) (sh Q) d (sh dQ) i hc hq).eqTrans
    ((cauchy_to_prior (sh Q) (sh dQ) (sh C) d i hq hc).eqTrans
      ((GaussianRationalFiniteSum.sum_succ priorBody i (data (sh Q) (sh C) (sh dQ) d i)).eqTrans
        (qadd_congr (.eqRefl _) ((prior_at (sh Q) (sh dQ) (sh C) d i i).eqTrans
          (qmul_congr (.eqRefl _) e₀)))))
  exact (split.eqTrans ((qadd_congr (.eqRefl _) recover).eqTrans (GaussianRationalLinearProduct.add_sub_right A p cp))).eqSymm

/-- Arbitrary-order derivative bounds for the actual computed quotient
coefficients, using the source coefficient caps and the center margin. -/
theorem computed_quotient_derivative_bound (P Q dP dQ M D K e : PTm n)
    (hP : Γ ⊢[PRAAx] coefficientBounds P dP M K) (hQ : Γ ⊢[PRAAx] coefficientBounds Q dQ M K)
    (hD : Γ ⊢[PRAAx] le one D) (h₀ : Γ ⊢[PRAAx] lower (exponentCoefficient Q dQ zero) one D)
    (he : Γ ⊢[PRAAx] le e K) :
    let V := reciprocal (exponentCoefficient Q dQ zero)
    let C := table P Q dP dQ V (succ K)
    Γ ⊢[PRAAx] bounded (natScale (fact e) (exponentCoefficient C (pred (succ K)) e))
      (fact e*((D*M)*pw (succ (K*(D*M))) e)) one := by
  intro V C
  have b := quotient_coefficients_bounded P Q C dP dQ (pred (succ K)) V M D K e hP hQ
    (inverse_bound _ one D (le_refl one) hD h₀) (computed_recursion P Q dP dQ V K) he
  exact bound_congr (natScale_as_product _ _).eqSymm (.eqRefl _) (.eqRefl _)
    (bounded_product_one (natural_point_bound _) b)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderComputedJet
