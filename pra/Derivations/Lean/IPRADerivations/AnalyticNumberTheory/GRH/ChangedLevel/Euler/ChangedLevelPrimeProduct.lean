import IPRADerivations.AnalyticNumberTheory.GRH.ChangedLevel.Euler.ChangedLevelPrimeMask
import IPRADerivations.AnalyticNumberTheory.GRH.Arithmetic.Gaussian.GaussianEulerCorrection
import IPRADerivations.Analysis.RationalArithmetic.FiniteProducts.FactorOperations.GaussianRationalRectangularProduct
import IPRADerivations.Core.BinderTactics
import IPRADerivations.Core.LogicTactics
import IPRADerivations.Core.RewriteTactics

/-!
# The finite correction product along the prime-step chain

Use one sample table for the whole chain. In the rectangular product
with edge and prime indices, an edge uses at most one prime slot.
After transposing, the exponent of each slot is its first-introduction
multiplicity, which is the difference of the endpoint correction bits.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.ChangedLevelPrimeProduct

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Valuation (isP isP_01 prime_of_isP isP_of_prime)
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open GaussianRationalFiniteProduct (qprod product_zero product_succ product_index_congr product_split
  offset_at product_congr_bounded)
open GaussianRationalProductAlgebra (oneTerms product_one_of_terms)
open GaussianRationalRectangularProduct (row row_at row_succ rectangle rectangle_at rowBody swap swap_at
  transpose)
open GaussianRationalHorner (qmul qzero)
open GaussianRationalMetric (qsub qsub_canonical subst_qsub)
open GaussianRationalSyntheticDivision (qmul_congr qsub_congr qone qone_canonical)
open GaussianReciprocalHorner (qmul_one_right)
open GaussianRationalReciprocal (power powerF power_zero power_canonical subst_power)
open GaussianRationalPowerAlgebra (power_add qmul_commutative power_one)
open GaussianRationalReconstruction (qsub_zero_right)
open GaussianEulerCorrection (correction factor factor_at factor_inactive factor_active mask_cases)
open ChangedLevelPrimeChain (level edge edge_le_target subst_level subst_edge)
open ChangedLevelPrimeMask (mask firstPrimeBit introductions introductions_succ introduction_count
  subst_firstPrimeBit)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The source modulus, quotient, and shared sample table for the edge fold. -/
def chainData (q m Z : PTm n) : PTm n := pairT q (pairT m Z)

private def base (p Z : PTm n) : PTm n := qsub qone (entry Z p)

ipra_subst chainData
ipra_subst base [subst_qsub,subst_entry]

private def cell : PTm 3 :=
  power (base (var 1) (sndT (sndT (var 2))))
    (firstPrimeBit (var 1) (level (fstT (var 2)) (fstT (sndT (var 2))) (var 0))
      (edge (fstT (sndT (var 2))) (var 0)))

/-- The source sample at the actual prime multiplier, selected only
when that prime first enters the chain. -/
def edgeFactor (i q m Z : PTm n) : PTm n :=
  power (base (edge m i) Z) (firstPrimeBit (edge m i) (level q m i) (edge m i))

/-- The factor at an edge, using the same packed data as the full fold. -/
def chainBody : PTm 2 :=
  edgeFactor (var 0) (fstT (var 1)) (fstT (sndT (var 1))) (sndT (sndT (var 1)))

def chainProduct (q m Z : PTm n) : PTm n := qprod chainBody m (chainData q m Z)

private def maskFactor (p q m Z : PTm n) : PTm n :=
  power (base p Z) (monus (mask p (q*m)) (mask p q))

private def maskBody : PTm 2 :=
  maskFactor (var 0) (fstT (var 1)) (fstT (sndT (var 1))) (sndT (sndT (var 1)))

/-- Product on precisely the prime slots newly selected by the
original correction mask. -/
def maskProduct (q m Z : PTm n) : PTm n := qprod maskBody (succ (q*m)) (chainData q m Z)

ipra_subst edgeFactor
ipra_subst chainProduct
ipra_subst maskFactor
ipra_subst maskProduct

private theorem cell_at (i p q m Z : PTm n) :
    Γ ⊢[PRAAx] inst3 cell i p (chainData q m Z) ≐
      power (base p Z) (firstPrimeBit p (level q m i) (edge m i)) := by
  have tail := snd_pair (Γ := Γ) q (pairT m Z)
  ipra_congr (power (base (var 1) (var 4))
    (firstPrimeBit (var 1) (level (var 2) (var 3) (var 0)) (edge (var 3) (var 0))) : PTm 5)
    with [.eqRefl i, .eqRefl p, fst_pair q (pairT m Z), tail.fstE, tail.sndE] using
      [cell,chainData,inst3,subst_power,subst_base,subst_firstPrimeBit,subst_level,subst_edge]

theorem chain_at (i q m Z : PTm n) :
    Γ ⊢[PRAAx] inst2 chainBody i (chainData q m Z) ≐ edgeFactor i q m Z := by
  have tail := snd_pair (Γ := Γ) q (pairT m Z)
  ipra_congr (edgeFactor (var 0) (var 1) (var 2) (var 3) : PTm 4)
    with [.eqRefl i, fst_pair q (pairT m Z), tail.fstE, tail.sndE]
    using [chainBody,chainData,inst2,subst_edgeFactor]

/-- The exact product on the first (i) edges of the fixed
quotient chain and the fixed sample table. -/
def chainPrefix (q m Z i : PTm n) : PTm n := qprod chainBody i (chainData q m Z)

ipra_subst chainPrefix

theorem chain_prefix_zero (q m Z : PTm n) : Γ ⊢[PRAAx] chainPrefix q m Z zero ≐ qone :=
  product_zero chainBody (chainData q m Z)

theorem chain_prefix_succ (q m Z i : PTm n) :
    Γ ⊢[PRAAx] chainPrefix q m Z (succ i) ≐ qmul (chainPrefix q m Z i) (edgeFactor i q m Z) :=
  (product_succ chainBody i (chainData q m Z)).eqTrans (qmul_congr (.eqRefl _) (chain_at i q m Z))

theorem chain_prefix_end (q m Z : PTm n) :
    Γ ⊢[PRAAx] chainPrefix q m Z m ≐ chainProduct q m Z :=
  .eqRefl _

theorem edge_factor_repeated (i q m Z : PTm n)
    (h : Γ ⊢[PRAAx] mask (edge m i) (level q m i) ≐ one) :
    Γ ⊢[PRAAx] edgeFactor i q m Z ≐ qone := by
  dsimp only [edgeFactor, firstPrimeBit]
  ipra_rw [h, monus_self, mul_zero, power_zero]

theorem edge_factor_padding (i q m Z : PTm n)
    (h : Γ ⊢[PRAAx] edge m i ≐ one) :
    Γ ⊢[PRAAx] edgeFactor i q m Z ≐ qone := by
  let d := edge m i
  have off : Γ ⊢[PRAAx] isP d ≐ zero := by
    ipra_rcases isP_01 d as h0 | h1 with [h]
    · exact h0
    · exact lt_irrefl one _ (lt_congr (.eqRefl one) h (prime_of_isP h1).andE₁)
  dsimp only [edgeFactor, firstPrimeBit]
  ipra_rw [off, zero_mul, zero_mul, power_zero]

theorem edge_factor_fresh (i q m Z : PTm n)
    (hp : Γ ⊢[PRAAx] prime (edge m i))
    (h : Γ ⊢[PRAAx] mask (edge m i) (level q m i) ≐ zero) :
    Γ ⊢[PRAAx] edgeFactor i q m Z ≐ qsub qone (entry Z (edge m i)) := by
  let d := edge m i
  have ex : Γ ⊢[PRAAx] firstPrimeBit d (level q m i) d ≐ one := by
    dsimp only [firstPrimeBit]
    ipra_rw [isP_of_prime hp, eqb_of_eq (.eqRefl d), h, monus_zero, one_mul, one_mul]
  exact (congrAp2 powerF ex (.eqRefl (base d Z))).eqTrans (power_one _ (qsub_canonical _ _))

private theorem mask_at (p q m Z : PTm n) :
    Γ ⊢[PRAAx] inst2 maskBody p (chainData q m Z) ≐ maskFactor p q m Z := by
  have tail := snd_pair (Γ := Γ) q (pairT m Z)
  ipra_congr (maskFactor (var 0) (var 1) (var 2) (var 3) : PTm 4)
    with [.eqRefl p, fst_pair q (pairT m Z), tail.fstE, tail.sndE]
    using [maskBody,chainData,inst2,subst_maskFactor]

private theorem at_other_slot (i p q m Z : PTm n) (hne : Γ ⊢[PRAAx] neg (p ≐ edge m i)) :
    Γ ⊢[PRAAx] inst3 cell i p (chainData q m Z) ≐ qone := by
  have ex : Γ ⊢[PRAAx] firstPrimeBit p (level q m i) (edge m i) ≐ zero :=
    mul_eq_zero_of_left (mul_eq_zero_of_right (eqb_of_ne hne))
  exact (cell_at i p q m Z).eqTrans
    ((congrAp2 powerF ex (.eqRefl _)).eqTrans (power_zero _))

private theorem row_prefix_one (i q m Z : PTm n) :
    Γ ⊢[PRAAx] row cell i (edge m i) (chainData q m Z) ≐ qone := by
  apply product_one_of_terms
  ipra_enter [h] using [oneTerms, subst_edge, subst_chainData, subst_pairT]
  have ne : _ ⊢[PRAAx] neg (var 0 ≐ edge (Syn.shift m) (Syn.shift i)) :=
    .impI (lt_irrefl _ _ (lt_congr Prf.hyp0 (.eqRefl _) h.wk))
  exact (row_at cell (Syn.shift i) (var 0) (chainData (Syn.shift q) (Syn.shift m) (Syn.shift Z))).eqTrans
    (at_other_slot (Syn.shift i) (var 0) (Syn.shift q) (Syn.shift m) (Syn.shift Z) ne)

private theorem row_suffix_one (i q m Z N : PTm n) :
    Γ ⊢[PRAAx] qprod (offB (rowBody cell)) N (pairT (succ (edge m i)) (pairT i (chainData q m Z))) ≐ qone := by
  apply product_one_of_terms
  ipra_enter [hj] using [oneTerms, subst_edge, subst_chainData, subst_pairT, ConciseIPRA.PTm.subst_succ]
  let Δ := lt (var 0) (Syn.shift N) :: Γ.map Fm.shift
  let d := edge (Syn.shift m) (Syn.shift i)
  let p := succ d+var 0
  have gt : Δ ⊢[PRAAx] lt d p := le_trans (le_refl (succ d)) (le_add_right (succ d) (var 0))
  have ne : Δ ⊢[PRAAx] neg (p ≐ d) := .impI (lt_irrefl d _ (lt_congr (.eqRefl d) Prf.hyp0 gt.wk))
  let x := chainData (Syn.shift q) (Syn.shift m) (Syn.shift Z)
  exact (offset_at (rowBody cell) (succ d) (var 0) (pairT (Syn.shift i) x)).eqTrans
    ((row_at cell (Syn.shift i) p x).eqTrans (at_other_slot (Syn.shift i) p (Syn.shift q) (Syn.shift m) (Syn.shift Z) ne))

private theorem edge_row (i q m Z : PTm n) (hq : Γ ⊢[PRAAx] le one q) (hm : Γ ⊢[PRAAx] le one m) :
    Γ ⊢[PRAAx] row cell i (succ (q*m)) (chainData q m Z) ≐ edgeFactor i q m Z := by
  let d := edge m i
  let x := pairT i (chainData q m Z)
  let N := succ (q*m)
  let M := monus N (succ d)
  have e : Γ ⊢[PRAAx] N ≐ succ d+M := eq_add_of_le (Order.succ_le_succ (edge_le_target q m i hq hm))
  have localEq := (cell_at (Γ := Γ) i d q m Z)
  have left : Γ ⊢[PRAAx] row cell i (succ d) (chainData q m Z) ≐ edgeFactor i q m Z :=
    (row_succ cell i d _).eqTrans ((qmul_congr (row_prefix_one i q m Z) localEq).eqTrans
      ((qmul_commutative _ _).eqTrans (qmul_one_right _ (power_canonical _ _))))
  exact (product_index_congr (rowBody cell) e (.eqRefl x)).eqTrans
    ((product_split (rowBody cell) (succ d) M x).eqTrans
      ((qmul_congr left (row_suffix_one i q m Z M)).eqTrans (qmul_one_right _ (power_canonical _ _))))

private def columnLaw (p q m Z i : PTm n) : Fm PTm n :=
  row (swap cell) p i (chainData q m Z) ≐ power (base p Z) (introductions p q m i)

ipra_subst columnLaw [GaussianRationalRectangularProduct.subst_row,subst_power]

private theorem column_power (p q m Z i : PTm n) : Γ ⊢[PRAAx] columnLaw p q m Z i := by
  ipra_qfind_at i with (columnLaw (Syn.shift p) (Syn.shift q) (Syn.shift m) (Syn.shift Z) (var 0))
    (by simp [columnLaw, Fm.QF]) [subst_columnLaw]
  · unfold columnLaw
    have z : Γ ⊢[PRAAx] introductions p q m zero ≐ zero := sum_zero _ _
    exact (product_zero _ _).eqTrans (((congrAp2 powerF z (.eqRefl _)).eqTrans (power_zero _)).eqSymm)
  · ipra_step [prev] using [subst_columnLaw]
    let j : PTm (n+1) := var 0
    let v := base (Syn.shift p) (Syn.shift Z)
    let ex := firstPrimeBit (Syn.shift p) (level (Syn.shift q) (Syn.shift m) j) (edge (Syn.shift m) j)
    have atj : (columnLaw (Syn.shift p) (Syn.shift q) (Syn.shift m) (Syn.shift Z) j :: Γ.map Fm.shift) ⊢[PRAAx]
        inst3 (swap cell) (Syn.shift p) j (chainData (Syn.shift q) (Syn.shift m) (Syn.shift Z)) ≐ power v ex := by
      simpa only [swap_at] using cell_at j (Syn.shift p) (Syn.shift q) (Syn.shift m) (Syn.shift Z)
    exact (row_succ (swap cell) (Syn.shift p) j (chainData (Syn.shift q) (Syn.shift m) (Syn.shift Z))).eqTrans
      ((qmul_congr prev atj).eqTrans
        ((congrAp2 powerF (introductions_succ (Syn.shift p) (Syn.shift q) (Syn.shift m) j)
          (.eqRefl v)).eqTrans (power_add v (introductions (Syn.shift p) (Syn.shift q) (Syn.shift m) j) ex)).eqSymm)

theorem chain_product_reindex (q m Z : PTm n) (hq : Γ ⊢[PRAAx] le one q) (hm : Γ ⊢[PRAAx] le one m) :
    Γ ⊢[PRAAx] chainProduct q m Z ≐ maskProduct q m Z := by
  let N := succ (q*m)
  let x := chainData q m Z
  have along : Γ ⊢[PRAAx] chainProduct q m Z ≐ rectangle cell m N x := by
    apply product_congr_bounded
    ipra_enter [hj] with [hq, hm] using [N, x, subst_chainData, subst_pairT, PTm.subst_mul, ConciseIPRA.PTm.subst_succ]
    exact (chain_at (var 0) (Syn.shift q) (Syn.shift m) (Syn.shift Z)).eqTrans
      ((edge_row (var 0) (Syn.shift q) (Syn.shift m) (Syn.shift Z) hq hm).eqSymm.eqTrans
        (rectangle_at cell (var 0) _ _).eqSymm)
  have across : Γ ⊢[PRAAx] rectangle (swap cell) N m x ≐ maskProduct q m Z := by
    apply product_congr_bounded
    ipra_enter [hp] with [hm] using [N, x, subst_chainData, subst_pairT]
    have e2 := (column_power (var 0) (Syn.shift q) (Syn.shift m) (Syn.shift Z) (Syn.shift m)).eqTrans
      ((congrAp2 powerF (introduction_count (var 0) (Syn.shift q) (Syn.shift m) hm) (.eqRefl _)).eqTrans
        (mask_at (var 0) (Syn.shift q) (Syn.shift m) (Syn.shift Z)).eqSymm)
    exact (rectangle_at (swap cell) (var 0) (Syn.shift m)
      (chainData (Syn.shift q) (Syn.shift m) (Syn.shift Z))).eqTrans e2
  exact along.eqTrans ((transpose cell m N x).eqTrans across)

private theorem mask_factor_eq_correction (p q m Z : PTm n)
    (sourceZero : Γ ⊢[PRAAx] mask p q ≐ one ⟶ entry Z p ≐ qzero) :
    Γ ⊢[PRAAx] maskFactor p q m Z ≐ factor (q*m) p (entry Z p) := by
  let Q := q*m
  let z := entry Z p
  dsimp only [maskFactor]
  ipra_rcases mask_cases Q p as off | on with [sourceZero]
  · have ex := (congrMonus off (.eqRefl (mask p q))).eqTrans (zero_monus _)
    exact ((congrAp2 powerF ex (.eqRefl (base p Z))).eqTrans (power_zero _)).eqTrans (factor_inactive Q p z off).eqSymm
  · ipra_rcases mask_cases q p as offq | onq with [sourceZero, on]
    · have ex := (congrMonus on offq).eqTrans (monus_zero one)
      exact ((congrAp2 powerF ex (.eqRefl (base p Z))).eqTrans (power_one _ (qsub_canonical _ _))).eqTrans
        (factor_active Q p z on).eqSymm
    · have ex := (congrMonus on onq).eqTrans (monus_self one)
      have localEq := (qsub_congr (.eqRefl qone) (Prf.impE sourceZero onq)).eqTrans
        (qsub_zero_right _ qone_canonical)
      exact ((congrAp2 powerF ex (.eqRefl (base p Z))).eqTrans (power_zero _)).eqTrans
        ((factor_active Q p z on).eqTrans localEq).eqSymm

/-- With source-prime slots identically zero, the chain product on the
shared table is exactly the original Euler correction fold. -/
theorem chain_product_eq_correction (q m Z : PTm n) (hq : Γ ⊢[PRAAx] le one q) (hm : Γ ⊢[PRAAx] le one m)
    (sourceZero : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift (succ (q*m))) ⟶
      mask (var 0) (Syn.shift q) ≐ one ⟶ entry (Syn.shift Z) (var 0) ≐ qzero)) :
    Γ ⊢[PRAAx] chainProduct q m Z ≐ correction (q*m) Z := by
  refine (chain_product_reindex q m Z hq hm).eqTrans ?_
  unfold maskProduct correction
  apply product_congr_bounded
  ipra_enter [hp] using [chainData, subst_pairT]
  have h : (lt (var 0) (Syn.shift q*Syn.shift m).succ :: Γ.map Fm.shift) ⊢[PRAAx]
      mask (var 0) (Syn.shift q) ≐ one ⟶ entry (Syn.shift Z) (var 0) ≐ qzero :=
    Prf.impE (by
      simpa only [Syn.shift, PTm.subst_mul, ConciseIPRA.PTm.subst_succ] using sourceZero.allOpen.wk) hp
  exact (mask_at (var 0) (Syn.shift q) (Syn.shift m) (Syn.shift Z)).eqTrans
    ((mask_factor_eq_correction (var 0) (Syn.shift q) (Syn.shift m) (Syn.shift Z) h).eqTrans
      (factor_at (Syn.shift q*Syn.shift m) (Syn.shift Z) (var 0)).eqSymm)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.ChangedLevelPrimeProduct
