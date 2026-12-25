import IPRADerivations.Analysis.LinearAlgebra.Local.RationalCyclicInclusionLink
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalIncludedFixed
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalUnitNorm
import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.ExactWeightIdealMatch
import IPRADerivations.DiophantineNumberTheory.Coprime

/-! # Transported presentation index and comaximal fiber multiplicity bound

Second part of the cyclic-contraction `SelectedProjection` construction:
1. `transport_productResidue`
2. `CyclicInclusion.lifted_kernel_weight_pow` (via `included_fixed`, `fixed_image`,
   `include_live`, `norm_congr`, and `Coprime.gcd_pow`)
3. `fiberLayers`, `fiberLayer`, and `fiber_count_le_of_kernel_subideal`

Placed outside `GRH/` with zero `GRH/` imports. -/

set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 16000

namespace LeanProofs.IPRA.AnalyticNumberTheory.PrimeDigitCharge

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Analysis.RationalBlockTriangular
  (matAdd matAdd_comm matAdd_assoc matAdd_zero_right matAdd_congr_matEq zeroMat subst_matAdd subst_zeroMat)
open LeanProofs.IPRA.Analysis.RationalCosetCode
  (code subst_code columnsIn columnsIn_iff latticeMem latticeMem_congr subst_latticeMem weight_id)
open LeanProofs.IPRA.Analysis.RationalDivision (rationalEq_refl)
open LeanProofs.IPRA.Analysis.RationalIntegralAdjugate (weight subst_weight)
open LeanProofs.IPRA.Analysis.RationalIntegralBlocks
  (integerRect subst_integerRect integer_zero integer_neg integer_add integer_mul)
open LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
open LeanProofs.IPRA.Analysis.RationalIntegralRepresentation.ClassTable
open LeanProofs.IPRA.Analysis.RationalLatticeBox (integer_column integerRectB formula_integerRectB)
open LeanProofs.IPRA.Analysis.RationalMatrixAlgebra
  (identityMat subst_identityMat matEq subst_matEq matEq_refl matEq_symm matEq_trans matMul matMul_assoc
   matMul_congr_left matMul_congr_right matMul_id_left
   condVal condVal_one condVal_zero subst_condVal)
open LeanProofs.IPRA.Analysis.RationalMatrixDistributivity (matMul_add_left matMul_add_right)
open LeanProofs.IPRA.Analysis.RationalMatrixScaling
  (scaleMat scaleMat_congr_matEq scaleMat_mul_left)
open LeanProofs.IPRA.Analysis.RationalMatrixTraceAndProjectors
  (matSub matSub_self matSub_congr_matEq matMul_sub_right matEq_of_matSub_zero subst_matSub)
open LeanProofs.IPRA.Analysis.RationalOrthogonalBasis (vecZero matEqB)
open LeanProofs.IPRA.Analysis.RationalPositiveDefiniteEquivalence
  (vecZero_congr_matEq vecZero_zeroMat matEq_zeroMat_of_vecZero)
open LeanProofs.IPRA.Analysis.RationalSignedInteger (natCode)
open LeanProofs.IPRA.Analysis.RationalStarAlgebraTraceForm
  (algMul subst_algMul regRep regRep_congr_matEq isRatAlg_leftUnit colOfMat subst_colOfMat)
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.DiophantineNumberTheory.Coprime (gcd_pow)
open LeanProofs.IPRA.Foundations.BoundedSyntax (BFm formula)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory mem_and_iff mem_neg_iff of_derivation)
open LeanProofs.IPRA.Foundations.GeneratedModels.TermHull (bounded_induction BoundedTest)
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.NaturalHistogram
  (count count_of_fiber_dvd fiberProduct subst_fiberProduct fiberProduct_zero fiberProduct_take fiberProduct_skip)

private theorem congrInst1_fm {n : ℕ} {Γ : List (Fm PTm n)} (body : PTm 1)
    {x x' : PTm n} (hx : Γ ⊢[PRAAx] x ≐ x') :
    Γ ⊢[PRAAx] inst1 body x ≐ inst1 body x' :=
  Prf.eqCongr body fun j => by fin_cases j; exact hx

private theorem matSub_congr_left_fm {n : ℕ} {Γ : List (Fm PTm n)} {A A' B M N : PTm n}
    (hA : Γ ⊢[PRAAx] matEq A A' M N) :
    Γ ⊢[PRAAx] matEq (matSub A B M N) (matSub A' B M N) M N :=
  matSub_congr_matEq hA (matEq_refl B M N)

private theorem subst_one_fm {n m : ℕ} (σ : Fin n → PTm m) :
    Syn.subst σ (one : PTm n) = one := by
  simp only [one, ConciseIPRA.PTm.subst_succ, ConciseIPRA.PTm.subst_zero]

private theorem subst_singleton_var0_fm (t : PTm 1) :
    Syn.subst (![var 0] : Fin 1 → PTm 1) t = t := by
  have h : (![var 0] : Fin 1 → PTm 1) = Syn.var := funext fun j => by fin_cases j; rfl
  rw [h, Syn.subst_id]

private theorem dvd_congr_right_fm {n : ℕ} {Γ : List (Fm PTm n)} {k b₁ b₂ : PTm n}
    (hb : Γ ⊢[PRAAx] b₁ ≐ b₂) (hd : Γ ⊢[PRAAx] dvd k b₁) :
    Γ ⊢[PRAAx] dvd k b₂ :=
  (congrAp2 remF hb.eqSymm (.eqRefl k)).eqTrans hd

private theorem int_algMul_fm {n : ℕ} {Γ : List (Fm PTm n)} {E e d D X Y : PTm n}
    (ord : Γ ⊢[PRAAx] orderData E e d D)
    (ix : Γ ⊢[PRAAx] integerRect X d one) (iy : Γ ⊢[PRAAx] integerRect Y d one) :
    Γ ⊢[PRAAx] integerRect (algMul E d X Y) d one :=
  integer_product ord.andE₂.andE₁ ix iy

private theorem algMul_scale_right_fm {n : ℕ} {Γ : List (Fm PTm n)}
    (s E d X Y : PTm n) :
    Γ ⊢[PRAAx] matEq (algMul E d X (scaleMat s Y d one)) (scaleMat s (algMul E d X Y) d one) d one :=
  scaleMat_mul_left s (regRep E d X) Y d d one

private theorem algMul_scale_left_fm {n : ℕ} {Γ : List (Fm PTm n)} {E e d D : PTm n}
    (ord : Γ ⊢[PRAAx] orderData E e d D) (s X Y : PTm n) :
    Γ ⊢[PRAAx] matEq (algMul E d (scaleMat s X d one) Y) (scaleMat s (algMul E d X Y) d one) d one :=
  ipra_chain matEq_trans [
    RationalCoupled.algMul_comm ord.andE₁.andE₁ (scaleMat s X d one) Y,
    algMul_scale_right_fm s E d Y X,
    scaleMat_congr_matEq (rationalEq_refl s) (RationalCoupled.algMul_comm ord.andE₁.andE₁ Y X)]

private theorem ideal_right_fm {n : ℕ} {Γ : List (Fm PTm n)} {E e d D A X T : PTm n}
    (ord : Γ ⊢[PRAAx] orderData E e d D) (a : Γ ⊢[PRAAx] fullIdeal E A d)
    (ix : Γ ⊢[PRAAx] integerRect X d one) (mx : Γ ⊢[PRAAx] latticeMem A d X)
    (it : Γ ⊢[PRAAx] integerRect T d one) :
    Γ ⊢[PRAAx] latticeMem A d (algMul E d X T) :=
  latticeMem_congr a.andE₁ a.andE₂.andE₁ ord.andE₂.andE₂.andE₂.andE₂
    (int_algMul_fm ord it ix) (int_algMul_fm ord ix it)
    (RationalCoupled.algMul_comm ord.andE₁.andE₁ T X) (ideal_left ord a it ix mx)

/-- Transporting a `productResidue` along a `UnitalTransport` matrix `V = transportMatrix p s I`. -/
theorem transport_productResidue
    {M : PRAModel} {x : M.V} {p s : OrderProgram} {I m k X Y G W : PTm 1}
    (inc : UnitalTransport M x p s I)
    (law : ∀ Z, preservesAction p s I Z ∈ theory M x)
    (r : productResidue p.enlarged.E p.enlarged.e p.d m k X Y G W ∈ theory M x) :
    let V := transportMatrix p s I
    let ap := fun Z => matMul V Z s.d p.d one
    productResidue s.enlarged.E s.enlarged.e s.d m k (ap X) (ap Y) (ap G) (ap W) ∈ theory M x := by
  intro V ap
  have t := inc.matrix law
  have hact := t.2.2.2 X
  ipra_derive [r, iv := t.1, hu := t.2.2.1, hact]
  have hmul : _ ⊢[PRAAx] matEq (algMul s.enlarged.E s.d (ap X) (ap Y))
      (ap (algMul p.enlarged.E p.d X Y)) s.d one :=
    ipra_chain matEq_trans [
      matEq_symm (matMul_assoc (regRep s.enlarged.E s.d (ap X)) V Y s.d s.d p.d one),
      matMul_congr_left Y s.d p.d one hact,
      matMul_assoc V (regRep p.enlarged.E p.d X) Y s.d p.d p.d one]
  have iX := r.andE₁
  have iY := r.andE₂.andE₁
  have iG := r.andE₂.andE₂.andE₁
  have iW := r.andE₂.andE₂.andE₂.andE₁
  have xy := r.andE₂.andE₂.andE₂.andE₂.andE₁
  have g_err := r.andE₂.andE₂.andE₂.andE₂.andE₂
  have xy' : _ ⊢[PRAAx] matEq (algMul s.enlarged.E s.d (ap X) (ap Y))
      (scaleMat (natCode m) (ap G) s.d one) s.d one :=
    ipra_chain matEq_trans [hmul,
      matMul_congr_right V s.d p.d one xy,
      scaleMat_mul_left (natCode m) V G s.d p.d one]
  have g_err' : _ ⊢[PRAAx] matEq (ap G)
      (matAdd s.enlarged.e (scaleMat (natCode k) (ap W) s.d one) s.d one) s.d one :=
    ipra_chain matEq_trans [
      matMul_congr_right V s.d p.d one g_err,
      matMul_add_right V p.enlarged.e (scaleMat (natCode k) W p.d one) s.d p.d one,
      matAdd_congr_matEq hu (scaleMat_mul_left (natCode k) V W s.d p.d one)]
  exact ipra_and [integer_mul iv iX, integer_mul iv iY, integer_mul iv iG, integer_mul iv iW,
    xy', g_err']

/-- If `S * I = I`, the lifted kernel of a prime-weight ideal of `p.enlarged`
inside `s.enlarged` has exact index `m^n`. -/
theorem _root_.LeanProofs.IPRA.Analysis.RationalIntegralRepresentation.CyclicInclusion.lifted_kernel_weight_pow
    {M : PRAModel} {x : M.V} {s p : OrderProgram} {S P I n 𝔭 m X Y : PTm 1}
    (c : CyclicInclusion M x s p S P I n)
    (orig : matEq (matMul S I s.d s.d p.d) I s.d p.d ∈ theory M x)
    (h𝔭 : fullIdeal p.enlarged.E 𝔭 p.d ∈ theory M x)
    (hw : (weight 𝔭 p.d ≐ m) ∈ theory M x)
    (mem_m : latticeMem 𝔭 p.d (scaleMat (natCode m) p.enlarged.e p.d one) ∈ theory M x)
    (pres : IdealPresentation M x p.enlarged.E p.enlarged.e p.d 𝔭 m m X Y) :
    let V := transportMatrix p s I
    (weight (idealKernel s.enlarged.E (identityMat s.d) s.d (matMul V Y s.d p.d one) m) s.d
      ≐ pw m n) ∈ theory M x := by
  intro V
  have op : orderData p.enlarged.E p.enlarged.e p.d p.enlarged.D ∈ theory M x :=
    ipra_fact [o := c.inclusion.source] => OrderProgram.enlarged_data (p := p) o
  have os : orderData s.enlarged.E s.enlarged.e s.d s.enlarged.D ∈ theory M x :=
    ipra_fact [o := c.inclusion.target] => OrderProgram.enlarged_data (p := s) o
  obtain ⟨G, W, r⟩ := pres.residue
  have r_s := transport_productResidue c.inclusion c.law r
  have ix : integerRect X p.d one ∈ theory M x := pres.integral.1
  have iVX : integerRect (matMul V X s.d p.d one) s.d one ∈ theory M x := ipra_fact [r_s] => r_s.andE₁
  have iVY : integerRect (matMul V Y s.d p.d one) s.d one ∈ theory M x := ipra_fact [r_s] => r_s.andE₂.andE₁
  have hS_fix : matEq (matMul (transportMatrix s s S) (matMul V X s.d p.d one) s.d s.d one)
      (matMul V X s.d p.d one) s.d one ∈ theory M x := by
    have hinc := c.included_fixed orig
    ipra_derive [hinc]
    exact matEq_trans (matEq_symm (matMul_assoc (transportMatrix s s S) V X s.d s.d p.d one))
      (matMul_congr_left X s.d p.d one hinc)
  let Y' := transportValue s p P (matMul V X s.d p.d one)
  have hproj_eq : matEq Y' X p.d one ∈ theory M x := by
    have hdesc := c.cyclic.descent
    have iY' : integerRect Y' p.d one ∈ theory M x :=
      (hdesc.projection.value iVX (hdesc.projects iVX hS_fix)).1
    have hVY' : matEq (matMul V Y' s.d p.d one) (matMul V X s.d p.d one) s.d one ∈ theory M x :=
      c.fixed_image iVX hS_fix
    let D := matSub Y' X p.d one
    have iD : integerRect D p.d one ∈ theory M x :=
      ipra_fact [iY', ix] => integer_add iY' (integer_neg ix)
    have hVD_zero : matEq (matMul V D s.d p.d one) (zeroMat s.d one) s.d one ∈ theory M x := by
      ipra_derive [hVY']
      exact matEq_trans (matMul_sub_right V Y' X s.d p.d one)
        (matEq_trans (matSub_congr_left_fm hVY') (matSub_self _ s.d one))
    have hD_zero : vecZero D p.d ∈ theory M x := by
      by_contra hnz
      have hlive := c.include_live iD (mem_neg_iff.mpr hnz)
      have hz := ipra_fact [hVD_zero] => vecZero_congr_matEq (matEq_symm hVD_zero) (vecZero_zeroMat s.d)
      exact ipra_fact [hlive, hz] => hlive.impE hz
    exact ipra_fact [hD_zero] => matEq_of_matSub_zero (matEq_zeroMat_of_vecZero hD_zero)
  have hnorm_eq : (norm s.enlarged.E s.d (matMul V X s.d p.d one) ≐
      pw (norm p.enlarged.E p.d X) n) ∈ theory M x := by
    have hfix := c.cyclic.descent.fixed_norm iVX hS_fix
    ipra_derive [hfix, hproj_eq]
    have hne := norm_congr p.enlarged.E hproj_eq
    exact hfix.eqTrans (congrAp2 powF (.eqRefl n) hne)
  have hdeg_s := ipra_fact [os, iVY, hm := pres.positive, r_s] =>
    (order_kernel_weight os iVY hm).eqTrans (presentation_degree os (order_ideal os) hm r_s)
  have hpw_eq := presentation_weight op h𝔭 mem_m pres
  have hdeg_p := ipra_fact [op, hm := pres.positive, r, hpw_eq, hw] =>
    (presentation_degree op (order_ideal op) hm r).eqSymm.eqTrans (hpw_eq.eqSymm.eqTrans hw)
  ipra_derive [hdeg_s, hnorm_eq, hdeg_p, dim := c.cyclic.dimension]
  have hpw_dim : _ ⊢[PRAAx] pw m s.d ≐ pw (pw m p.d) n :=
    (congrAp2 powF (dim.eqTrans (mul_comm n p.d)) (.eqRefl m)).eqTrans (pw_pow m p.d n).eqSymm
  exact ipra_chain [hdeg_s,
    Gcd.congrGcd hpw_dim hnorm_eq,
    gcd_pow (pw m p.d) (norm p.enlarged.E p.d X) n,
    congrAp2 powF (.eqRefl n) hdeg_p]

/-- Primitive-recursive fiber layer iteration over rows `i` where `hit(i, z) = 1` and `m(i, z) = p`. -/
def fiberLayers (b : ClassTable) (hit : PTm 2) (p : PTm 1) : PTm 2 :=
  let u := inst1 p (var 2)
  let t := inst2 b.T (var 0) (var 2)
  let m := inst2 b.m (var 0) (var 2)
  let h := inst2 hit (var 0) (var 2)
  let adv : PTm 3 :=
    condVal (eqb h one * eqb m u)
      (idealKernel (inst1 b.E (var 2)) (var 1) (inst1 b.d (var 2)) t u) (var 1)
  ap2 (rec2 (identityMat b.d) adv) (var 0) (var 1)

def fiberLayer (b : ClassTable) (hit : PTm 2) (p i : PTm 1) : PTm 1 :=
  inst2 (fiberLayers b hit p) i (var 0)

theorem fiberLayer_zero (b : ClassTable) (hit : PTm 2) (p : PTm 1)
    {Γ : List (Fm PTm 1)} :
    Γ ⊢[PRAAx] fiberLayer b hit p zero ≐ identityMat b.d := by
  unfold fiberLayer fiberLayers
  simp only [inst2, subst_ap2, Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]
  let adv : PTm 3 := condVal (eqb (inst2 hit (var 0) (var 2)) one * eqb (inst2 b.m (var 0) (var 2)) (inst1 p (var 2)))
    (idealKernel (inst1 b.E (var 2)) (var 1) (inst1 b.d (var 2)) (inst2 b.T (var 0) (var 2)) (inst1 p (var 2))) (var 1)
  have h := rec2_zero (Γ := Γ) (identityMat b.d) adv (var 0 : PTm 1)
  rw [subst_singleton_var0_fm] at h
  exact h

theorem fiberLayer_succ (b : ClassTable) (hit : PTm 2) (p i : PTm 1)
    {Γ : List (Fm PTm 1)} :
    Γ ⊢[PRAAx] fiberLayer b hit p (succ i) ≐
      condVal (eqb (inst2 hit i (var 0)) one * eqb (b.modulus i) p)
        (idealKernel b.E (fiberLayer b hit p i) b.d (b.left i) p)
        (fiberLayer b hit p i) := by
  unfold fiberLayer fiberLayers
  simp only [inst2, subst_ap2, Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]
  let adv : PTm 3 := condVal (eqb (inst2 hit (var 0) (var 2)) one * eqb (inst2 b.m (var 0) (var 2)) (inst1 p (var 2)))
    (idealKernel (inst1 b.E (var 2)) (var 1) (inst1 b.d (var 2)) (inst2 b.T (var 0) (var 2)) (inst1 p (var 2))) (var 1)
  have h := rec2_succ (Γ := Γ) (identityMat b.d) adv i (var 0)
  dsimp only [adv] at h
  simp only [subst_condVal, subst_eqb, subst_idealKernel, subst_inst1, subst_inst2,
    PTm.subst_mul, Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, inst1_var, subst_one_fm] at h
  exact h

theorem fiberLayer_take {b : ClassTable} {hit : PTm 2} {p i : PTm 1}
    {Γ : List (Fm PTm 1)}
    (hh : Γ ⊢[PRAAx] inst2 hit i (var 0) ≐ one)
    (hm : Γ ⊢[PRAAx] b.modulus i ≐ p) :
    Γ ⊢[PRAAx] fiberLayer b hit p (succ i) ≐
      idealKernel b.E (fiberLayer b hit p i) b.d (b.left i) p := by
  have hb : Γ ⊢[PRAAx] eqb (inst2 hit i (var 0)) one * eqb (b.modulus i) p ≐ one :=
    (congrMul (eqb_of_eq hh) (eqb_of_eq hm)).eqTrans (one_mul one)
  exact (fiberLayer_succ b hit p i).eqTrans (condVal_one hb)

theorem fiberLayer_skip {b : ClassTable} {hit : PTm 2} {p i : PTm 1}
    {Γ : List (Fm PTm 1)}
    (hmiss : Γ ⊢[PRAAx] eqb (inst2 hit i (var 0)) one * eqb (b.modulus i) p ≐ zero) :
    Γ ⊢[PRAAx] fiberLayer b hit p (succ i) ≐ fiberLayer b hit p i :=
  (fiberLayer_succ b hit p i).eqTrans (condVal_zero hmiss)

theorem fiberLayer_full {M : PRAModel} {x : M.V} {b : ClassTable} {hit : PTm 2}
    {N p j : PTm 1}
    (hvalid : b.Valid M x N) (hp : le one p ∈ theory M x) (hj : le j N ∈ theory M x) :
    fullIdeal b.E (fiberLayer b hit p j) b.d ∈ theory M x := by
  refine bounded_induction (M := M) (x := x)
    (P := fun i => fullIdeal b.E (fiberLayer b hit p i) b.d ∈ theory M x)
    j (bounded_fullIdeal (Syn.shift b.E)
        (inst2 (fiberLayers b hit p) (var 0) (Syn.shift (var 0 : PTm 1))) (Syn.shift b.d)) ?_ ?_ ?_
  · intro i
    simp only [fiberLayer, subst_fullIdeal, subst_inst2, Syn.subst_var, Syn.inst_zero,
      Syn.subst_inst_shift]
  · ipra_derive [ord := hvalid.ord]
    ipra_rw [fiberLayer_zero b hit p] using [subst_fullIdeal]
    exact order_ideal ord
  · intro i hi a
    by_cases htake : (inst2 hit i (var 0) ≐ one) ∈ theory M x ∧ (b.modulus i ≐ p) ∈ theory M x
    · have inside := ipra_fact [hi, hj] => lt_of_lt_of_le hi hj
      ipra_derive [ord := hvalid.ord, a, it := hvalid.left_integral inside, hp,
        hh := htake.1, hm := htake.2]
      ipra_rw [fiberLayer_take hh hm] using [subst_fullIdeal]
      exact kernel_full ord a it hp
    · have hzero : (eqb (inst2 hit i (var 0)) one * eqb (b.modulus i) p ≐ zero) ∈ theory M x := by
        by_cases hh : (inst2 hit i (var 0) ≐ one) ∈ theory M x
        · have hne : (b.modulus i ≐ p) ∉ theory M x := fun hm => htake ⟨hh, hm⟩
          ipra_derive [ne := mem_neg_iff.mpr hne]
          exact (congrMul (.eqRefl _) (eqb_of_ne ne)).eqTrans (mul_zero _)
        · ipra_derive [ne := mem_neg_iff.mpr hh]
          exact (congrMul (eqb_of_ne ne) (.eqRefl _)).eqTrans (zero_mul _)
      ipra_derive [hzero, a]
      ipra_rw [fiberLayer_skip hzero] using [subst_fullIdeal]
      exact a

theorem fiberLayer_weight_eq_fiberProduct
    {M : PRAModel} {x : M.V} {b : ClassTable} {hit : PTm 2} {N p j : PTm 1}
    (hvalid : b.Valid M x N) (hp : le one p ∈ theory M x) (hj : le j N ∈ theory M x)
    (hmod : ∀ i, lt i j ∈ theory M x → (inst2 hit i (var 0) ≐ one) ∈ theory M x →
      (b.modulus i ≐ p) ∈ theory M x) :
    (fiberProduct hit b.degreeProgram j (var 0) one ≐ weight (fiberLayer b hit p j) b.d)
      ∈ theory M x := by
  let φ := fiberProduct hit b.degreeProgram (var 0) (Syn.shift (var 0 : PTm 1)) one ≐
    weight (inst2 (fiberLayers b hit p) (var 0) (Syn.shift (var 0 : PTm 1))) (Syn.shift b.d)
  refine bounded_induction (M := M) (x := x)
    (P := fun i => (fiberProduct hit b.degreeProgram i (var 0) one ≐
      weight (fiberLayer b hit p i) b.d) ∈ theory M x)
    j (BoundedTest.qf (φ := φ) trivial) ?_ ?_ ?_
  · intro i
    simp only [φ, Fm.subst_eq, subst_fiberProduct, subst_weight, fiberLayer, subst_inst2,
      Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift, subst_one_fm]
  · ipra_derive []
    ipra_rw [fiberLayer_zero b hit p] using [subst_weight]
    exact (fiberProduct_zero _ _ _ _).eqTrans (weight_id _).eqSymm
  · intro i hi ih
    have inside := ipra_fact [hi, hj] => lt_of_lt_of_le hi hj
    by_cases hh : (inst2 hit i (var 0) ≐ one) ∈ theory M x
    · have hm := hmod i hi hh
      obtain ⟨_, _, _, _, _, pair⟩ := hvalid.pair i inside
      have a := fiberLayer_full (hit := hit) hvalid hp (ipra_fact [inside] => le_of_lt inside)
      ipra_derive [ih, hh, hm, ord := hvalid.ord, a, base := hvalid.ideal, hp, pair]
      ipra_rw [hm] at pair using [ClassTable.modulus, subst_kernelPair]
      ipra_rw [fiberLayer_take hh hm] using [subst_weight]
      have k := kernel_full ord a pair.andE₁ hp
      have inc := (kernel_data ord a pair.andE₁ hp).andE₂.andE₂
      have step := (subideal_index k a inc).andE₂.eqSymm.eqTrans
        (congrMul (.eqRefl _) (kernel_degree_uniform ord a base pair))
      have take := fiberProduct_take b.degreeProgram hh
      rw [degreeProgram_at] at take
      have hdeg_eq := Prf.eqCongr (kernelDegree (Syn.shift b.E) (Syn.shift b.A) (Syn.shift b.d)
        (Syn.shift (b.left i)) (var 0)) (σ := ![b.modulus i, var 0]) (σ' := ![p, var 0])
        (fun j => by fin_cases j; exact hm; exact Prf.eqRefl (var 0))
      have hsh1 : ∀ (t : PTm 1), Syn.subst (![b.modulus i, var 0] : Fin 2 → PTm 1) (Syn.shift t) = t := fun t => by
        rw [Syn.subst_shift]; exact subst_singleton_var0_fm t
      have hsh2 : ∀ (t : PTm 1), Syn.subst (![p, var 0] : Fin 2 → PTm 1) (Syn.shift t) = t := fun t => by
        rw [Syn.subst_shift]; exact subst_singleton_var0_fm t
      simp only [subst_kernelDegree, Syn.subst_var, Matrix.cons_val_zero, hsh1, hsh2] at hdeg_eq
      exact ipra_chain [take, congrMul ih hdeg_eq, step.eqSymm]
    · have hzero : (eqb (inst2 hit i (var 0)) one * eqb (b.modulus i) p ≐ zero) ∈ theory M x := by
        ipra_derive [ne := mem_neg_iff.mpr hh]
        exact (congrMul (eqb_of_ne ne) (.eqRefl _)).eqTrans (zero_mul _)
      ipra_derive [ih, ne := mem_neg_iff.mpr hh, hzero]
      ipra_rw [fiberLayer_skip hzero] using [subst_weight]
      exact ipra_chain [fiberProduct_skip b.degreeProgram ne, ih]

/-- Primitive-recursive search for the first column of `K_k` lying outside `K_i`.
`var 0` is column index `r`; `var 1` packs `pairT (pairT i k) z`. -/
private def sepColBody (b : ClassTable) (p : PTm 1) : PTm 2 :=
  let r := var 0
  let ik := fstT (var 1)
  let i := fstT ik
  let k := sndT ik
  let z := sndT (var 1)
  let E := inst1 b.E z
  let d := inst1 b.d z
  let m := inst1 p z
  let Ki := idealKernel E (identityMat d) d (inst2 b.T i z) m
  let Kk := idealKernel E (identityMat d) d (inst2 b.T k z) m
  let col := colOfMat Kk r d
  eqb (code Ki d col) (code Ki d (zeroMat d one))

private def sepCol (b : ClassTable) (p i k : PTm 1) : PTm 1 :=
  let r := Search.mu (sepColBody b p) b.d (pairT (pairT i k) (var 0))
  let Kk := idealKernel b.E (identityMat b.d) b.d (b.left k) p
  colOfMat Kk r b.d

private def sepV (b : ClassTable) (p i k : PTm 1) : PTm 1 :=
  splitPower b.E b.e b.d (sepCol b p i k) p

private def sepU (b : ClassTable) (p i k : PTm 1) : PTm 1 :=
  matSub b.e (sepV b p i k) b.d one

private theorem inst2_sepColBody (b : ClassTable) (p r i k : PTm 1)
    {Γ : List (Fm PTm 1)} :
    Γ ⊢[PRAAx] inst2 (sepColBody b p) r (pairT (pairT i k) (var 0)) ≐
      eqb (code (idealKernel b.E (identityMat b.d) b.d (b.left i) p) b.d
            (colOfMat (idealKernel b.E (identityMat b.d) b.d (b.left k) p) r b.d))
          (code (idealKernel b.E (identityMat b.d) b.d (b.left i) p) b.d (zeroMat b.d one)) := by
  change Γ ⊢[PRAAx] Syn.subst ![r, pairT (pairT i k) (var 0)] (sepColBody b p) ≐ _
  simp only [sepColBody, subst_eqb, subst_code, subst_idealKernel, subst_identityMat, subst_colOfMat,
    subst_zeroMat, subst_fstT, subst_sndT, subst_inst1, subst_inst2, Syn.subst_var,
    Matrix.cons_val_zero, Matrix.cons_val_one, subst_one_fm]
  have hf1 : Γ ⊢[PRAAx] fstT (fstT (pairT (pairT i k) (var 0))) ≐ i :=
    (congrFst (fst_pair (pairT i k) (var 0))).eqTrans (fst_pair i k)
  have hs1 : Γ ⊢[PRAAx] sndT (fstT (pairT (pairT i k) (var 0))) ≐ k :=
    (congrSnd (fst_pair (pairT i k) (var 0))).eqTrans (snd_pair i k)
  have hz : Γ ⊢[PRAAx] sndT (pairT (pairT i k) (var 0)) ≐ var 0 := snd_pair (pairT i k) (var 0)
  have hE := congrInst1_fm b.E hz
  have hd := congrInst1_fm b.d hz
  have hm := congrInst1_fm p hz
  have hTi := congrInst2 b.T hf1 hz
  have hTk := congrInst2 b.T hs1 hz
  simp only [inst1_var] at hE hd hm
  let tmpl : PTm 6 :=
    eqb (RationalCosetCode.code (idealKernel (var 0) (identityMat (var 1)) (var 1) (var 3) (var 2)) (var 1)
          (colOfMat (idealKernel (var 0) (identityMat (var 1)) (var 1) (var 4) (var 2))
            (var 5) (var 1)))
        (RationalCosetCode.code (idealKernel (var 0) (identityMat (var 1)) (var 1) (var 3) (var 2)) (var 1)
          (zeroMat (var 1) one))
  have hcongr := Prf.eqCongr tmpl (σ := ![inst1 b.E (sndT (pairT (pairT i k) (var 0))),
      inst1 b.d (sndT (pairT (pairT i k) (var 0))),
      inst1 p (sndT (pairT (pairT i k) (var 0))),
      inst2 b.T (fstT (fstT (pairT (pairT i k) (var 0)))) (sndT (pairT (pairT i k) (var 0))),
      inst2 b.T (sndT (fstT (pairT (pairT i k) (var 0)))) (sndT (pairT (pairT i k) (var 0))),
      r])
    (σ' := ![b.E, b.d, p, b.left i, b.left k, r]) (fun j => by
      fin_cases j
      · exact hE
      · exact hd
      · exact hm
      · exact hTi
      · exact hTk
      · exact Prf.eqRefl r)
  simp only [tmpl, subst_eqb, subst_code, subst_idealKernel, subst_identityMat, subst_colOfMat,
    subst_zeroMat, Syn.subst_var, subst_one_fm,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
    Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons] at hcongr
  exact hcongr

private theorem sepPair_spec
    {M : PRAModel} {x : M.V} {b : ClassTable} {K p i k : PTm 1}
    (ord : orderData b.E b.e b.d b.D ∈ theory M x)
    (hlist : b.PrimeList M x K)
    (hp : prime p ∈ theory M x)
    (hk : lt k K ∈ theory M x)
    (hi : lt i k ∈ theory M x)
    (hmi : (b.modulus i ≐ p) ∈ theory M x)
    (hmk : (b.modulus k ≐ p) ∈ theory M x) :
    let U := sepU b p i k
    let V := sepV b p i k
    integerRect U b.d one ∈ theory M x ∧
    integerRect V b.d one ∈ theory M x ∧
    matEq (matAdd U V b.d one) b.e b.d one ∈ theory M x ∧
    latticeMem (idealKernel b.E (identityMat b.d) b.d (b.left i) p) b.d U ∈ theory M x ∧
    ∃ W, integerRect W b.d one ∈ theory M x ∧
      matEq (algMul b.E b.d (b.left k) V) (scaleMat (natCode p) W b.d one) b.d one ∈ theory M x := by
  intro U V
  have hp_pos : le one p ∈ theory M x := ipra_fact [hp] => le_of_lt hp.andE₁
  have hiK : lt i K ∈ theory M x := ipra_fact [hi, hk] => lt_of_lt_of_le hi (le_of_lt hk)
  have ki : PrimeKernel M x b.E b.d p (b.left i) := (hlist.kernel i hiK).change_modulus hmi
  have kk : PrimeKernel M x b.E b.d p (b.left k) := (hlist.kernel k hk).change_modulus hmk
  have hnf : ¬ KernelLE M x b.E b.d p (b.left k) (b.left i) :=
    fun hle => hlist.fresh k i hk hi (ipra_fact [hmk, hmi] => hmk.eqTrans hmi.eqSymm)
      (fun X ix mx => by
        have mx' : latticeMem (idealKernel b.E (identityMat b.d) b.d (b.left k) p) b.d X ∈ theory M x := by
          ipra_derive [hmk, mx]; ipra_rw [hmk] at mx using [subst_latticeMem, subst_idealKernel]; exact mx
        have h := hle X ix mx'
        ipra_derive [hmk, h]; ipra_rw [hmk] using [subst_latticeMem, subst_idealKernel]; exact h)
  have hnot_cols : ¬ columnsIn (idealKernel b.E (identityMat b.d) b.d (b.left i) p)
      (idealKernel b.E (identityMat b.d) b.d (b.left k) p) b.d b.d ∈ theory M x :=
    fun hc => hnf ((kernelLE_iff ord hp_pos kk.integral ki.integral).mpr hc)
  have hex_col : ∃ r, lt r b.d ∈ theory M x ∧
      (inst2 (sepColBody b p) r (pairT (pairT i k) (var 0)) ≐ zero) ∈ theory M x := by
    by_contra hnone
    apply hnot_cols
    refine columnsIn_iff.mpr fun r hr => ?_
    by_contra hne
    apply hnone
    refine ⟨r, hr, ?_⟩
    have hb_eq : _ ∈ theory M x := of_derivation .nil (inst2_sepColBody b p r i k)
    exact ipra_fact [hb_eq, ne := mem_neg_iff.mpr hne] => hb_eq.eqTrans (eqb_of_ne ne)
  obtain ⟨r0, hr0, hbody0⟩ := hex_col
  have hfound := ipra_fact [hbody0, hr0] => Search.search_found hbody0 hr0
  let r := Search.mu (sepColBody b p) b.d (pairT (pairT i k) (var 0))
  have hr_lt : lt r b.d ∈ theory M x := ipra_fact [hfound] => hfound.andE₁
  have hr_body : (inst2 (sepColBody b p) r (pairT (pairT i k) (var 0)) ≐ zero) ∈ theory M x :=
    ipra_fact [hfound] => hfound.andE₂.andE₁
  have hKk_full : fullIdeal b.E (idealKernel b.E (identityMat b.d) b.d (b.left k) p) b.d ∈ theory M x :=
    ipra_fact [ord, it := kk.integral, hp_pos] => kernel_full ord (order_ideal ord) it hp_pos
  have hcol_int : integerRect (sepCol b p i k) b.d one ∈ theory M x :=
    ipra_fact [hKk_full, hr_lt] => integer_column hKk_full.andE₁ hr_lt
  have hcol_hit : latticeMem (idealKernel b.E (identityMat b.d) b.d (b.left k) p) b.d
      (sepCol b p i k) ∈ theory M x :=
    ipra_fact [ord, hKk_full, hr_lt] => ideal_column ord hKk_full hr_lt
  have hcol_out : latticeMem (idealKernel b.E (identityMat b.d) b.d (b.left i) p) b.d
      (sepCol b p i k) ∉ theory M x := by
    intro hmem
    have hb_eq : _ ∈ theory M x := of_derivation .nil (inst2_sepColBody b p r i k)
    have h1 := ipra_fact [hb_eq, hmem] => hb_eq.eqTrans (eqb_of_eq hmem)
    exact ipra_fact [h1, hr_body] => succ_ne_zero (h1.eqSymm.eqTrans hr_body)
  obtain ⟨P, _, iV, iU, iP, _, hVP, hsplit, _, _, mU⟩ := ki.split ord hp_pos hcol_int hcol_out
  have hsplit' : matEq (matAdd U V b.d one) b.e b.d one ∈ theory M x :=
    ipra_fact [hsplit] => matEq_trans (matAdd_comm U V b.d one) hsplit
  have mV : latticeMem (idealKernel b.E (identityMat b.d) b.d (b.left k) p) b.d V ∈ theory M x := by
    ipra_derive [ord, hp_pos, iv := kk.integral, hcol_int, hcol_hit, iV, iP, hVP]
    have a := order_ideal ord
    have bk := kernel_full ord a iv hp_pos
    exact latticeMem_congr bk.andE₁ bk.andE₂.andE₁ ord.andE₂.andE₂.andE₂.andE₂
      (integer_product ord.andE₂.andE₁ hcol_int iP) iV (matEq_symm hVP)
      (ideal_product ord.andE₁.andE₁ ord.andE₂.andE₁ bk.andE₁ bk.andE₂.andE₁
        ord.andE₂.andE₂.andE₂.andE₂ bk.andE₂.andE₂ hcol_int hcol_hit iP)
  have hdiv : ∃ W, integerRect W b.d one ∈ theory M x ∧
      matEq (algMul b.E b.d (b.left k) V) (scaleMat (natCode p) W b.d one) b.d one ∈ theory M x := by
    have img := ipra_fact [ord, it := kk.integral, hp_pos, iV, mV] =>
      kernel_image ord (order_ideal ord) it hp_pos iV mV
    obtain ⟨_, t⟩ := mem_and_iff.mp img
    obtain ⟨iW, t⟩ := mem_and_iff.mp t
    obtain ⟨_, eq⟩ := mem_and_iff.mp t
    exact ⟨_, iW, eq⟩
  exact ⟨iU, iV, hsplit', mU, hdiv⟩

private def sepAccStep (b : ClassTable) (hit : PTm 2) (p k : PTm 1) : PTm 3 :=
  let i := var 0
  let st := var 1
  let z := var 2
  let E := inst1 b.E z
  let d := inst1 b.d z
  let U0 := fstT st
  let V0 := sndT st
  let kk := inst1 k z
  let pp := inst1 p z
  let vik := splitPower E (inst1 b.e z) d
    (colOfMat (idealKernel E (identityMat d) d (inst2 b.T kk z) pp)
      (Search.mu (sepColBody b p) d (pairT (pairT i kk) z)) d) pp
  let uik := matSub (inst1 b.e z) vik d one
  let take := eqb (inst2 hit i z) one * eqb (inst2 b.m i z) pp
  condVal take (pairT (algMul E d uik U0) (matAdd (algMul E d vik U0) V0 d one)) st

/-- General comaximal fiber multiplicity bound for an atomic `ClassTable`:
if every taken row `i < J` (`hit i = 1`) has `b.modulus i ≐ p` and contains a fixed
full ideal `L_p` (`weight L_p b.d ≐ pw p n`), then `count hit J (var 0) one ≤ n`. -/
theorem fiber_count_le_of_kernel_subideal
    {M : PRAModel} {x : M.V} {b : ClassTable} {hit : PTm 2} {K N J p n L_p : PTm 1}
    (ord : orderData b.E b.e b.d b.D ∈ theory M x)
    (hlist : b.PrimeList M x K)
    (hvalid : b.withPartners.Valid M x N)
    (hJK : le J K ∈ theory M x)
    (hj : le J N ∈ theory M x)
    (hp : prime p ∈ theory M x)
    (hmod : ∀ i, lt i J ∈ theory M x → (inst2 hit i (var 0) ≐ one) ∈ theory M x →
      (b.modulus i ≐ p) ∈ theory M x)
    (hdeg : ∀ i, lt i J ∈ theory M x → (inst2 hit i (var 0) ≐ one) ∈ theory M x →
      le p (b.degree i) ∈ theory M x)
    (hLp_full : fullIdeal b.E L_p b.d ∈ theory M x)
    (hLp_wt : (weight L_p b.d ≐ pw p n) ∈ theory M x)
    (hin : ∀ i, lt i J ∈ theory M x → (inst2 hit i (var 0) ≐ one) ∈ theory M x →
      ∀ Z, InIdeal M x L_p b.d Z →
        latticeMem (idealKernel b.E (identityMat b.d) b.d (b.left i) p) b.d Z ∈ theory M x) :
    le (count hit J (var 0) one) n ∈ theory M x := by
  have hp_pos : le one p ∈ theory M x := ipra_fact [hp] => le_of_lt hp.andE₁
  have hcol : columnsIn (fiberLayer b hit p J) L_p b.d b.d ∈ theory M x := by
    refine columnsIn_iff.mpr fun r hr => ?_
    let Z := colOfMat L_p r b.d
    have iz : integerRect Z b.d one ∈ theory M x :=
      ipra_fact [hLp_full, hr] => integer_column hLp_full.andE₁ hr
    have mz : latticeMem L_p b.d Z ∈ theory M x :=
      ipra_fact [ord, hLp_full, hr] => ideal_column ord hLp_full hr
    have hZ_in_layer : ∀ k, le k J ∈ theory M x →
        latticeMem (fiberLayer b hit p k) b.d Z ∈ theory M x := by
      intro k hk
      let φ := latticeMem (inst2 (fiberLayers b hit p) (var 0) (Syn.shift (var 0 : PTm 1)))
        (Syn.shift b.d) (Syn.shift Z)
      refine bounded_induction (M := M) (x := x)
        (P := fun i => latticeMem (fiberLayer b hit p i) b.d Z ∈ theory M x)
        k (BoundedTest.qf (φ := φ) trivial) ?_ ?_ ?_
      · intro i
        simp only [φ, fiberLayer, subst_latticeMem, subst_inst2, Syn.subst_var, Syn.inst_zero,
          Syn.subst_inst_shift]
      · ipra_derive [ord, iz]
        ipra_rw [fiberLayer_zero b hit p] using [subst_latticeMem]
        exact order_member ord iz
      · intro i hi ih
        have hiJ : lt i J ∈ theory M x := ipra_fact [hi, hk] => lt_of_lt_of_le hi hk
        have hiN : lt i N ∈ theory M x := ipra_fact [hiJ, hj] => lt_of_lt_of_le hiJ hj
        have hiK : lt i K ∈ theory M x := ipra_fact [hiJ, hJK] => lt_of_lt_of_le hiJ hJK
        by_cases hh : (inst2 hit i (var 0) ≐ one) ∈ theory M x
        · have hm := hmod i hiJ hh
          have hZ_ki := hin i hiJ hh Z ⟨iz, mz⟩
          let pair (t : PTm 1) := ap2 (rec2 (pairT b.e (zeroMat b.d one)) (sepAccStep b hit p i)) t (var 0)
          let U' (t : PTm 1) := fstT (pair t)
          let V' (t : PTm 1) := sndT (pair t)
          have hstep_eq : ∀ t,
              (pair (succ t) ≐ condVal (eqb (inst2 hit t (var 0)) one * eqb (b.modulus t) p)
                (pairT (algMul b.E b.d (sepU b p t i) (U' t))
                  (matAdd (algMul b.E b.d (sepV b p t i) (U' t)) (V' t) b.d one))
                (pair t)) ∈ theory M x := by
            intro t
            ipra_derive []
            have h := rec2_succ (Γ := []) (pairT b.e (zeroMat b.d one)) (sepAccStep b hit p i) t (var 0)
            simp only [sepAccStep, Search.mu, subst_condVal, subst_pairT, subst_fstT,
              subst_sndT, subst_eqb, PTm.subst_mul, subst_matSub, subst_matAdd, subst_algMul,
              subst_splitPower, subst_colOfMat, subst_idealKernel, subst_identityMat,
              subst_ap2, subst_inst1, subst_inst2, Syn.subst_var, Matrix.cons_val_zero,
              Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons,
              inst1_var, subst_one_fm] at h
            exact h
          have hzero_eq : (pair zero ≐ pairT b.e (zeroMat b.d one)) ∈ theory M x := by
            ipra_derive []
            have h := rec2_zero (Γ := []) (pairT b.e (zeroMat b.d one)) (sepAccStep b hit p i) (var 0 : PTm 1)
            rw [subst_singleton_var0_fm] at h
            exact h
          let P_f (t : PTm 1) : Prop :=
            integerRect (U' t) b.d one ∈ theory M x ∧
            integerRect (V' t) b.d one ∈ theory M x ∧
            latticeMem (fiberLayer b hit p t) b.d (U' t) ∈ theory M x ∧
            matEq (matAdd (U' t) (V' t) b.d one) b.e b.d one ∈ theory M x ∧
            latticeMem (idealKernel b.E (identityMat b.d) b.d (b.left i) p) b.d (V' t) ∈ theory M x
          let φ_acc : Fm PTm 2 :=
            let st := ap2 (rec2 (pairT b.e (zeroMat b.d one)) (sepAccStep b hit p i)) (var 0) (Syn.shift (var 0 : PTm 1))
            let uu := fstT st
            let vv := sndT st
            let dd := Syn.shift b.d
            let EE := Syn.shift b.E
            let ee := Syn.shift b.e
            let pp := Syn.shift p
            let ii := Syn.shift (b.left i)
            let fl := inst2 (fiberLayers b hit p) (var 0) (Syn.shift (var 0 : PTm 1))
            integerRect uu dd one ⋏
            integerRect vv dd one ⋏
            latticeMem fl dd uu ⋏
            matEq (matAdd uu vv dd one) ee dd one ⋏
            latticeMem (idealKernel EE (identityMat dd) dd ii pp) dd vv
          have htest_acc : BoundedTest φ_acc := by
            let st := ap2 (rec2 (pairT b.e (zeroMat b.d one)) (sepAccStep b hit p i)) (var 0) (Syn.shift (var 0 : PTm 1))
            let uu := fstT st
            let vv := sndT st
            let dd := Syn.shift b.d
            let ee := Syn.shift b.e
            let pp := Syn.shift p
            let ii := Syn.shift (b.left i)
            let fl := inst2 (fiberLayers b hit p) (var 0) (Syn.shift (var 0 : PTm 1))
            let b3 : BFm 2 := .eq (code fl dd uu) (code fl dd (zeroMat dd one))
            let b5 : BFm 2 := .eq (code (idealKernel (Syn.shift b.E) (identityMat dd) dd ii pp) dd vv)
              (code (idealKernel (Syn.shift b.E) (identityMat dd) dd ii pp) dd (zeroMat dd one))
            refine ⟨.and (integerRectB uu dd one) (.and (integerRectB vv dd one)
              (.and b3 (.and (matEqB (matAdd uu vv dd one) ee dd one) b5))), fun _ _ => ?_⟩
            simp only [φ_acc, b3, b5, formula, formula_integerRectB]
            rfl
          have hind : P_f i := bounded_induction (M := M) (x := x) (P := P_f) i
            htest_acc
            (fun t => by
              simp only [φ_acc, mem_and_iff, Fm.subst_and,
                subst_integerRect, subst_latticeMem, subst_matEq, subst_matAdd,
                subst_idealKernel, subst_identityMat, subst_fstT, subst_sndT,
                subst_ap2, subst_inst2, Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift,
                subst_one_fm]
              rfl)
            (by
              refine ⟨?_, ?_, ?_, ?_, ?_⟩
              · ipra_derive [ord, hzero_eq]
                dsimp only [U']
                ipra_rw [hzero_eq, fst_pair] using [subst_integerRect]
                exact ord.andE₂.andE₂.andE₁
              · ipra_derive [hzero_eq]
                dsimp only [V']
                ipra_rw [hzero_eq, snd_pair] using [subst_integerRect]
                exact integer_zero b.d one
              · ipra_derive [ord, hzero_eq]
                dsimp only [U']
                ipra_rw [fiberLayer_zero b hit p, hzero_eq, fst_pair] using [subst_latticeMem]
                exact order_member ord ord.andE₂.andE₂.andE₁
              · ipra_derive [hzero_eq]
                dsimp only [U', V']
                ipra_rw [hzero_eq, fst_pair, snd_pair] using [subst_matEq, subst_matAdd]
                exact matAdd_zero_right b.e b.d one
              · ipra_derive [hzero_eq]
                dsimp only [V']
                ipra_rw [hzero_eq, snd_pair] using [subst_latticeMem]
                exact .eqRefl _)
            (by
              intro t ht ih
              have ht_lt_J : lt t J ∈ theory M x := ipra_fact [ht, hiJ] => lt_of_lt_of_le ht (le_of_lt hiJ)
              have ht_lt_N : lt t N ∈ theory M x := ipra_fact [ht_lt_J, hj] => lt_of_lt_of_le ht_lt_J hj
              obtain ⟨iU0, iV0, mU0, hsp0, mV0⟩ := ih
              by_cases hht : (inst2 hit t (var 0) ≐ one) ∈ theory M x
              · have hmt := hmod t ht_lt_J hht
                obtain ⟨iu_ti, iv_ti, hsp_ti, mu_ti, _, iW_ti, hdiv_ti⟩ :=
                  sepPair_spec ord hlist hp hiK ht hmt hm
                have hbt : (eqb (inst2 hit t (var 0)) one * eqb (b.modulus t) p ≐ one) ∈ theory M x :=
                  ipra_fact [hht, hmt] => (congrMul (eqb_of_eq hht) (eqb_of_eq hmt)).eqTrans (one_mul one)
                have hpt : (pair (succ t) ≐
                    pairT (algMul b.E b.d (sepU b p t i) (U' t))
                      (matAdd (algMul b.E b.d (sepV b p t i) (U' t)) (V' t) b.d one)) ∈ theory M x :=
                  ipra_fact [h := hstep_eq t, hbt] => h.eqTrans (condVal_one hbt)
                have hUt : (U' (succ t) ≐ algMul b.E b.d (sepU b p t i) (U' t)) ∈ theory M x :=
                  ipra_fact [hpt] => (congrFst hpt).eqTrans (fst_pair _ _)
                have hVt : (V' (succ t) ≐
                    matAdd (algMul b.E b.d (sepV b p t i) (U' t)) (V' t) b.d one) ∈ theory M x :=
                  ipra_fact [hpt] => (congrSnd hpt).eqTrans (snd_pair _ _)
                have hft := fiberLayer_full (b := b.withPartners) (hit := hit) hvalid hp_pos (ipra_fact [ht_lt_N] => le_of_lt ht_lt_N)
                have hki_full := ipra_fact [ord, it := hvalid.left_integral hiN, hp_pos] =>
                  kernel_full ord (order_ideal ord) it hp_pos
                refine ⟨?_, ?_, ?_, ?_, ?_⟩
                · ipra_derive [ord, hUt, iu_ti, iU0]
                  ipra_rw [hUt] using [subst_integerRect]
                  exact int_algMul_fm ord iu_ti iU0
                · ipra_derive [ord, hVt, iv_ti, iU0, iV0]
                  ipra_rw [hVt] using [subst_integerRect]
                  exact integer_add (int_algMul_fm ord iv_ti iU0) iV0
                · ipra_derive [ord, hft, ht_it := hvalid.left_integral ht_lt_N, hp_pos,
                    hht, hmt, hUt, iu_ti, iU0, mU0, mu_ti]
                  ipra_rw [fiberLayer_take hht hmt, hUt] using [subst_latticeMem]
                  have o := order_ideal ord
                  ipra_rcases kernel_image ord o ht_it hp_pos iu_ti mu_ti as ⟨_, iQ, _, hTQ⟩
                  exact kernel_member ord hft ht_it hp_pos
                    (int_algMul_fm ord iu_ti iU0) (ideal_left ord hft iu_ti iU0 mU0)
                    (int_algMul_fm ord iQ iU0) (ideal_left ord hft iQ iU0 mU0)
                    (ipra_chain matEq_trans [
                      matEq_symm (RationalSelectedTests.algMul_assoc ord.andE₁.andE₁.andE₁ (b.left t) (sepU b p t i) (U' t)),
                      matMul_congr_left (U' t) b.d b.d one (regRep_congr_matEq (E := b.E) hTQ),
                      algMul_scale_left_fm ord (natCode p) _ (U' t)])
                · ipra_derive [ord, hUt, hVt, hsp_ti, hsp0]
                  ipra_rw [hUt, hVt] using [subst_matEq, subst_matAdd]
                  exact ipra_chain matEq_trans [
                    matEq_symm (matAdd_assoc _ _ _ b.d one),
                    matAdd_congr_matEq
                      (matEq_trans
                        (matEq_symm (matMul_add_left (regRep b.E b.d (sepU b p t i))
                          (regRep b.E b.d (sepV b p t i)) (U' t) b.d b.d one))
                        (matEq_trans
                          (matMul_congr_left (U' t) b.d b.d one
                            (matEq_symm (RationalStarAlgebraTraceForm.regRep_add b.E b.d _ _)))
                          (matEq_trans
                            (matMul_congr_left (U' t) b.d b.d one
                              (regRep_congr_matEq (E := b.E) hsp_ti))
                            (matEq_trans
                              (matMul_congr_left (U' t) b.d b.d one (isRatAlg_leftUnit ord.andE₁.andE₁.andE₁))
                              (matMul_id_left (U' t) b.d one)))))
                      (matEq_refl _ b.d one),
                    hsp0]
                · ipra_derive [ord, hki_full, hVt, iv_ti, iU0, iV0, iW_ti, hdiv_ti, mV0, hp_pos,
                    hi_it := hvalid.left_integral hiN]
                  ipra_rw [hVt] using [subst_latticeMem]
                  have mv1 := kernel_multiple ord (order_ideal ord) hi_it hp_pos
                    iv_ti iW_ti hdiv_ti iU0 (order_member ord iU0)
                  exact ideal_add hki_full.andE₁ hki_full.andE₂.andE₁ ord.andE₂.andE₂.andE₂.andE₂
                    (int_algMul_fm ord iv_ti iU0) mv1 iV0 mV0
              · have hzero : (eqb (inst2 hit t (var 0)) one * eqb (b.modulus t) p ≐ zero) ∈ theory M x := by
                  ipra_derive [ne := mem_neg_iff.mpr hht]
                  exact (congrMul (eqb_of_ne ne) (.eqRefl _)).eqTrans (zero_mul _)
                have hpt : (pair (succ t) ≐ pair t) ∈ theory M x :=
                  ipra_fact [h := hstep_eq t, hzero] => h.eqTrans (condVal_zero hzero)
                have hUt : (U' (succ t) ≐ U' t) ∈ theory M x := ipra_fact [hpt] => congrFst hpt
                have hVt : (V' (succ t) ≐ V' t) ∈ theory M x := ipra_fact [hpt] => congrSnd hpt
                refine ⟨?_, ?_, ?_, ?_, ?_⟩
                · ipra_derive [hUt, iU0]; ipra_rw [hUt] using [subst_integerRect]; exact iU0
                · ipra_derive [hVt, iV0]; ipra_rw [hVt] using [subst_integerRect]; exact iV0
                · ipra_derive [hzero, hUt, mU0]
                  ipra_rw [fiberLayer_skip hzero, hUt] using [subst_latticeMem]; exact mU0
                · ipra_derive [hUt, hVt, hsp0]
                  ipra_rw [hUt, hVt] using [subst_matEq, subst_matAdd]; exact hsp0
                · ipra_derive [hVt, mV0]; ipra_rw [hVt] using [subst_latticeMem]; exact mV0)
          obtain ⟨iU, iV, mU, hsplit, mV⟩ := hind
          have a := fiberLayer_full (b := b.withPartners) (hit := hit) hvalid hp_pos (ipra_fact [hiN] => le_of_lt hiN)
          have it := hvalid.left_integral hiN
          ipra_derive [ord, a, it, hp_pos, iz, ih, hZ_ki, hh, hm, iU, iV, mU, hsplit, mV]
          ipra_rw [fiberLayer_take hh hm] using [subst_latticeMem]
          have o := order_ideal ord
          ipra_rcases kernel_image ord o it hp_pos iz hZ_ki as ⟨_, iQ, _, hTQ⟩
          ipra_rcases kernel_image ord o it hp_pos iV mV as ⟨_, iW, _, hdiv⟩
          have base := ord.andE₂.andE₁
          have hd := ord.andE₂.andE₂.andE₂.andE₂
          have iUZ := integer_product base iU iz
          have iVZ := integer_product base iV iz
          have hleft : _ ⊢[PRAAx]
              latticeMem (idealKernel b.E (fiberLayer b hit p i) b.d (b.left i) p) b.d
                (algMul b.E b.d (U' i) Z) :=
            kernel_member ord a it hp_pos iUZ (ideal_right_fm ord a iU mU iz)
              (integer_product base iU iQ) (ideal_right_fm ord a iU mU iQ)
              (ipra_chain matEq_trans [
                matEq_symm (RationalSelectedTests.algMul_assoc ord.andE₁.andE₁.andE₁ (b.left i) (U' i) Z),
                matMul_congr_left Z b.d b.d one (regRep_congr_matEq (E := b.E)
                  (RationalCoupled.algMul_comm ord.andE₁.andE₁ (b.left i) (U' i))),
                RationalSelectedTests.algMul_assoc ord.andE₁.andE₁.andE₁ (U' i) (b.left i) Z,
                matMul_congr_right (regRep b.E b.d (U' i)) b.d b.d one hTQ,
                algMul_scale_right_fm (natCode p) b.E b.d (U' i) _])
          have hright : _ ⊢[PRAAx]
              latticeMem (idealKernel b.E (fiberLayer b hit p i) b.d (b.left i) p) b.d
                (algMul b.E b.d (V' i) Z) :=
            kernel_multiple ord a it hp_pos iV iW hdiv iz ih
          have kfull := kernel_full ord a it hp_pos
          exact latticeMem_congr kfull.andE₁ kfull.andE₂.andE₁ hd
            (integer_add iUZ iVZ) iz
            (ipra_chain matEq_trans [
              matEq_symm (matMul_add_left (regRep b.E b.d (U' i)) (regRep b.E b.d (V' i)) Z b.d b.d one),
              matMul_congr_left Z b.d b.d one
                (matEq_symm (RationalStarAlgebraTraceForm.regRep_add b.E b.d (U' i) (V' i))),
              matMul_congr_left Z b.d b.d one (regRep_congr_matEq (E := b.E) hsplit),
              matMul_congr_left Z b.d b.d one (isRatAlg_leftUnit ord.andE₁.andE₁.andE₁),
              matMul_id_left Z b.d one])
            (ideal_add kfull.andE₁ kfull.andE₂.andE₁ hd iUZ hleft iVZ hright)
        · have hzero : (eqb (inst2 hit i (var 0)) one * eqb (b.modulus i) p ≐ zero) ∈ theory M x := by
            ipra_derive [ne := mem_neg_iff.mpr hh]
            exact (congrMul (eqb_of_ne ne) (.eqRefl _)).eqTrans (zero_mul _)
          ipra_derive [hzero, ih]
          ipra_rw [fiberLayer_skip hzero] using [subst_latticeMem]
          exact ih
    exact hZ_in_layer J (of_derivation .nil (le_refl J))
  have hwt := fiberLayer_weight_eq_fiberProduct (b := b.withPartners) (hit := hit) hvalid hp_pos hj hmod
  have hLfull := fiberLayer_full (b := b.withPartners) (hit := hit) hvalid hp_pos hj
  have hdvd : dvd (fiberProduct hit b.degreeProgram J (var 0) one) (pw p n) ∈ theory M x :=
    ipra_fact [hLfull, hLp_full, hcol, hwt, hLp_wt] =>
      dvd_congr_left hwt.eqSymm (dvd_congr_right_fm hLp_wt
        (dvd_of_multiple (subideal_index hLp_full hLfull hcol).andE₂.eqSymm))
  refine count_of_fiber_dvd (ipra_fact [hp] => hp.andE₁) ?_ hdvd
  intro i hi hh
  rw [degreeProgram_at]
  exact hdeg i hi hh

end LeanProofs.IPRA.AnalyticNumberTheory.PrimeDigitCharge
