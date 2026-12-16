import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalOrbitPairing
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalWeightedInner
import IPRADerivations.Core.Fubini

/-! # Positive type of natural kernels with a rational Gram representation

Clear both weighted sums with the same denominator. Testing a signed
vector amounts to comparing its two mixed terms with the two diagonal
terms for the positive and negative parts. -/

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 6800

namespace LeanProofs.IPRA.Analysis.RationalNaturalKernel

open_ipra
open RationalSymmetricFactorization (symmetric positivePivots symmetric_positive_nonzero
  subst_symmetric subst_positivePivots)
open RationalMetricTraceInequalities (hsInner hsInner_symm subst_hsInner)
open RationalMatrixAverages (weighted subst_weighted)
open RationalMatrixFamilies (weighted_inner test_at testBody testData subst_testData)
open RationalClearedSums (cleared_sum clears weights)
open GaussianRationalSyntheticBounds (natCode natCode_add natCode_multiply natCode_congr
  natCode_nonnegative subst_natCode)
open RationalArithmetic (multiply multiply_monotone subst_multiply)
open RationalAlgebra (multiply_add multiply_congr add_congr)
open RationalNaturalProducts (multiply_interchange)
open RationalArgmin (rationalEq subst_rationalEq rationalLE_congr)
open RationalDivision (rationalEq_of_eq rationalEq_refl multiply_rationalEq_congr)
open RationalOrthogonalBasis (le_of_natCode_le)
open RationalProjectedEnergy (twice_inner)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def cells (K : PTm 3) (a b : PTm 2) : PTm 3 :=
  inst2 a (var 0) (sndT (var 2)) *
    (inst2 b (var 1) (sndT (var 2)) * inst3 K (var 0) (var 1) (fstT (var 2)))

def form (K : PTm 3) (a b : PTm 2) (N y r : PTm n) :=
  ap2 (sumF (oB (cells K a b))) N (pairT N (pairT y r))

ipra_subst form

theorem cells_at (K : PTm 3) (a b : PTm 2) (i j y r : PTm n) :
    Γ ⊢[PRAAx] inst3 (cells K a b) i j (pairT y r) ≐
      inst2 a i r * (inst2 b j r * inst3 K i j y) := by
  change Γ ⊢[PRAAx] Syn.subst ![i,j,pairT y r] (cells K a b) ≐ _
  simp only [cells,PTm.subst_mul,subst_inst2,subst_inst3,subst_sndT,subst_fstT,
    Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,
    Matrix.head_cons,Matrix.tail_cons]
  ipra_pair_simp using [subst_inst2,subst_inst3]

def represents (K : PTm 3) (F : PTm 2) (G m D x y i j : PTm n) :=
  rationalEq (multiply (natCode D) (hsInner G G (inst2 F i x) (inst2 F j x) m m))
    (natCode (inst3 K i j y))

def gramRow (K : PTm 3) (F : PTm 2) (G m D N x y i : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift N) ⟶ represents K F (Syn.shift G) (Syn.shift m)
    (Syn.shift D) (Syn.shift x) (Syn.shift y) (Syn.shift i) (var 0))

def gram (K : PTm 3) (F : PTm 2) (G m D N x y : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift N) ⟶ gramRow K F (Syn.shift G) (Syn.shift m)
    (Syn.shift D) (Syn.shift N) (Syn.shift x) (Syn.shift y) (var 0))

ipra_subst represents [subst_rationalEq,subst_multiply,subst_natCode,subst_hsInner]
ipra_subst gramRow [Syn.subst_shift,Syn.shift_subst]
ipra_subst gram [Syn.subst_shift,Syn.shift_subst]

def coefficients (a : PTm 2) : PTm 2 := natCode a

private theorem coefficients_at (a : PTm 2) (i r : PTm n) :
    inst2 (coefficients a) i r = natCode (inst2 a i r) := subst_natCode _ _

def mix (F a : PTm 2) (m N x r : PTm n) := weighted (coefficients a) F N r x m

ipra_subst mix [subst_weighted]

private theorem clear_test (a F : PTm 2) (G A m r x i : PTm n) {D W : PTm n}
    (h : Γ ⊢[PRAAx] rationalEq (multiply (natCode D) (hsInner G G A (inst2 F i x) m m))
      (natCode W)) :
    Γ ⊢[PRAAx] multiply (natCode D)
      (inst2 (testBody (coefficients a) F) i (testData G G A m r x)) ≐
        natCode (inst2 a i r * W) := by
  refine (multiply_congr (.eqRefl _) (test_at _ _ _ _ _ _ _ _ _)).eqTrans ?_
  rw [coefficients_at]
  exact (multiply_interchange _ _ _).eqTrans
    ((multiply_rationalEq_congr (rationalEq_refl _) h).eqTrans (natCode_multiply _ _))

private theorem mix_row (a b : PTm 2) (r : PTm n) {K : PTm 3} {F : PTm 2}
    {G m D N x y i : PTm n} (h : Γ ⊢[PRAAx] gramRow K F G m D N x y i) :
    Γ ⊢[PRAAx] multiply (natCode (inst2 a i r * D))
      (hsInner G G (inst2 F i x) (mix F b m N x r) m m) ≐
        natCode (inst2 (oB (cells K a b)) i (pairT N (pairT y r))) := by
  refine (multiply_congr (.eqRefl _) (weighted_inner _ _ _ _ _ _ _ _ _)).eqTrans ?_
  refine Prf.eqTrans ?_ (natCode_congr (oB_at _ _ _ _)).eqSymm
  apply cleared_sum
  unfold clears
  ipra_enter [hj] using [subst_rationalEq,subst_multiply,subst_natCode,subst_testData,subst_inst2]
  ipra_scope j sh Δ shifting [G,m,D,x,y,i,r]
  have e := clear_test b F G' (inst2 F i' x') m' r' x' j (h.allOpen.wk.impE hj)
  apply rationalEq_of_eq
  rw [inst2_rowB]
  ipra_rw [fst_pair _ _,snd_pair _ _,cells_at K a b _ _ _ _] using [subst_natCode,subst_inst3]
  refine (multiply_congr (natCode_multiply _ _).eqSymm (.eqRefl _)).eqTrans ?_
  exact (RationalAlgebra.multiply_associative _ _ _).eqTrans
    ((multiply_congr (.eqRefl _) e).eqTrans (natCode_multiply _ _))

theorem form_eq (a b : PTm 2) (r : PTm n) {K : PTm 3} {F : PTm 2}
    {G m D N x y : PTm n}
    (gs : Γ ⊢[PRAAx] symmetric G m) (gp : Γ ⊢[PRAAx] positivePivots G m)
    (h : Γ ⊢[PRAAx] gram K F G m D N x y) :
    Γ ⊢[PRAAx] multiply (natCode D)
      (hsInner G G (mix F a m N x r) (mix F b m N x r) m m) ≐ natCode (form K a b N y r) := by
  have sym := hsInner_symm G G (mix F a m N x r) (mix F b m N x r) m m gs gs
    (symmetric_positive_nonzero G m gs gp)
  refine (multiply_congr (.eqRefl _) (sym.eqTrans
    (weighted_inner (coefficients a) F _ _ _ _ _ _ _))).eqTrans ?_
  apply cleared_sum
  unfold clears
  ipra_enter [hi] with [gs,gp] using [subst_rationalEq,subst_multiply,subst_natCode,
    subst_testData,subst_inst2,subst_mix,subst_symmetric,subst_positivePivots]
  ipra_scope i sh Δ shifting [r]
  have row := mix_row a b r' (h.allOpen.wk.impE hi)
  apply rationalEq_of_eq
  refine (multiply_congr (.eqRefl _) (test_at _ _ _ _ _ _ _ _ _)).eqTrans ?_
  rw [coefficients_at]
  refine (multiply_interchange _ _ _).eqTrans ?_
  refine (RationalAlgebra.multiply_associative _ _ _).eqSymm.eqTrans ?_
  exact (multiply_congr (natCode_multiply _ _)
    (hsInner_symm _ _ _ _ _ _ gs gs (symmetric_positive_nonzero _ _ gs gp))).eqTrans row

theorem positive (a b : PTm 2) (r : PTm n) {K : PTm 3} {F : PTm 2}
    {G m D N x y : PTm n}
    (gs : Γ ⊢[PRAAx] symmetric G m) (gp : Γ ⊢[PRAAx] positivePivots G m)
    (h : Γ ⊢[PRAAx] gram K F G m D N x y) :
    Γ ⊢[PRAAx] le (form K a b N y r + form K b a N y r)
      (form K a a N y r + form K b b N y r) := by
  let X := mix F a m N x r
  let Y := mix F b m N x r
  have le := twice_inner (X := Y) (Y := X) gs gp gs gp
  have sym := hsInner_symm G G X Y m m gs gs (symmetric_positive_nonzero G m gs gp)
  have flipped := (multiply_congr (.eqRefl _) sym).eqTrans (form_eq b a r gs gp h)
  apply le_of_natCode_le
  exact rationalLE_congr
    ((multiply_add _ _ _).eqTrans ((add_congr (form_eq a b r gs gp h) flipped).eqTrans
      (natCode_add _ _)))
    ((multiply_add _ _ _).eqTrans ((add_congr (form_eq a a r gs gp h) (form_eq b b r gs gp h)).eqTrans
      (natCode_add _ _)))
    (multiply_monotone _ _ _ (natCode_nonnegative D) le)

#print axioms positive


open RationalIndependentColumns (isometries subst_isometries)
open RationalGreedySubspaceSelection (translateEnergyBody greedy199Param subst_greedy199Param)
open RationalProjectedEnergy (orbitTerm orbitData subst_orbitData weightData leftAction
  subst_leftAction weight_pairing)
open RationalFiniteSum (denominator subst_denominator)

def relative (q W : PTm 2) : PTm 3 :=
  inst2 W (inst2 q (var 1) (pairT (var 0) (fstT (var 2)))) (sndT (var 2))

theorem relative_at (q W : PTm 2) (i j w x : PTm n) :
    Γ ⊢[PRAAx] inst3 (relative q W) i j (pairT w x) ≐ inst2 W (inst2 q j (pairT i w)) x := by
  change Γ ⊢[PRAAx] Syn.subst ![i,j,pairT w x] (relative q W) ≐ _
  simp only [relative,subst_inst2,subst_sndT,subst_fstT,subst_pairT,
    Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,
    Matrix.head_cons,Matrix.tail_cons]
  ipra_pair_simp using [subst_inst2,subst_pairT]

theorem relative_gram (A : PTm n) {U p q : PTm 2} {G H N m s y w : PTm n}
    (gs : Γ ⊢[PRAAx] symmetric G m) (gp : Γ ⊢[PRAAx] positivePivots G m)
    (hs : Γ ⊢[PRAAx] symmetric H s) (hp : Γ ⊢[PRAAx] positivePivots H s)
    (iso : Γ ⊢[PRAAx] isometries U G N m y)
    (act : Γ ⊢[PRAAx] leftAction U p q N m y w) :
    Γ ⊢[PRAAx] gram (relative q (weights (orbitTerm U))) (translateEnergyBody U)
      G m (denominator (orbitTerm U) N (orbitData G H A m s y)) N
        (greedy199Param G H A m s y) (pairT w (weightData U G H A N m s y)) := by
  unfold gram gramRow weightData
  ipra_enter [hi,hj] with [gs,gp,hs,hp,iso,act] using [subst_represents,
    subst_symmetric,subst_positivePivots,subst_isometries,subst_leftAction,subst_denominator,
    subst_orbitData,subst_greedy199Param,RationalClearedSums.subst_params]
  unfold represents
  ipra_rw [relative_at q _ _ _ _ _] using [subst_rationalEq,subst_natCode]
  exact weight_pairing _ gs gp hs hp iso act hi hj

theorem orbit_positive (a b : PTm 2) (r A : PTm n) {U p q : PTm 2} {G H N m s y w : PTm n}
    (gs : Γ ⊢[PRAAx] symmetric G m) (gp : Γ ⊢[PRAAx] positivePivots G m)
    (hs : Γ ⊢[PRAAx] symmetric H s) (hp : Γ ⊢[PRAAx] positivePivots H s)
    (iso : Γ ⊢[PRAAx] isometries U G N m y)
    (act : Γ ⊢[PRAAx] leftAction U p q N m y w) :
    let K := relative q (weights (orbitTerm U))
    let z := pairT w (weightData U G H A N m s y)
    Γ ⊢[PRAAx] le (form K a b N z r + form K b a N z r)
      (form K a a N z r + form K b b N z r) :=
  positive a b r gs gp (relative_gram A gs gp hs hp iso act)

#print axioms orbit_positive

end LeanProofs.IPRA.Analysis.RationalNaturalKernel
