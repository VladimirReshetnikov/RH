import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalRegularCoefficients
import IPRADerivations.Foundations.MixedRadix

/-! # Central coefficients of a regular kernel

For a class function `c`, the kernel with entries `c(i⁻¹ j)` reads
`c(g)` along the diagonal translated by `g`. Write `i = g⁻¹ t` and
`b = i⁻¹ g`. Then `i⁻¹ t = b i` and `g = i b`, so cyclic invariance
of the coefficient gives the result. -/

set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 16000

namespace LeanProofs.IPRA.Analysis.RationalProjectedEnergy.Regular

open_ipra
open LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot.Coded.Simultaneous
  (total subst_total args subst_args permutation permutes_ranks permutation_compose)
open LeanProofs.IPRA.Foundations.MixedRadix (pos_of_lt)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalPermutationSum (range_at inverse_at)
open RationalArgmin (rationalEq subst_rationalEq)
open RationalDivision (rationalEq_of_eq rationalEq_trans)
open RationalPermutationSum (key)

variable {n : ℕ} {Γ : List (Fm PTm n)} {c : PTm 2} {q p d f N u w i j g t : PTm n}

def relativeBody (c : PTm 2) : PTm 2 := inst2 c (sndT (sndT (var 0))) (var 1)

def centralKernel (c : PTm 2) (N u w : PTm n) := kernel (relativeBody c) one one N u w

ipra_subst centralKernel [subst_kernel]

theorem relativeBody_at (c : PTm 2) (x y g w : PTm n) :
    Γ ⊢[PRAAx] inst2 (relativeBody c) (pairT x (pairT y g)) w ≐ inst2 c g w := by
  ipra_eval [relativeBody,subst_inst2]
  change Γ ⊢[PRAAx] inst2 c (sndT (sndT (pairT x (pairT y g)))) w ≐ _
  ipra_rw* [snd_pair] using [subst_inst2]

theorem centralKernel_at (c : PTm 2) (u w : PTm n)
    (hi : Γ ⊢[PRAAx] lt i N) (hj : Γ ⊢[PRAAx] lt j N) :
    Γ ⊢[PRAAx] cell (centralKernel c N u w) i j ≐
      inst2 c (inst2 (permutation true) j (pairT i u)) w := by
  have h : Γ ⊢[PRAAx] N ≐ one*N := (one_mul N).eqSymm
  refine (kernel_at (relativeBody c) u w (lt_congr (.eqRefl _) h hi)
    (lt_congr (.eqRefl _) h hj)).eqTrans ?_
  unfold key
  refine (relativeBody_at c _ _ _ _).eqTrans ?_
  have ri := (Division.div_mod_of_lt (pos_of_lt hi) hi).andE₂
  have rj := (Division.div_mod_of_lt (pos_of_lt hj) hj).andE₂
  exact congrInst2 c (congrInst2 _ rj (Common.congrPairT ri (.eqRefl _))) (.eqRefl _)

def centralRow (c : PTm 2) (N u w i : PTm n) :=
  let product := fun a b => inst2 (permutation false) b (pairT a (Syn.shift u))
  Fm.all (lt (var 0) (Syn.shift N) ⟶
    rationalEq (inst2 c (product (Syn.shift i) (var 0)) (Syn.shift w))
      (inst2 c (product (var 0) (Syn.shift i)) (Syn.shift w)))

def central (c : PTm 2) (N u w : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift N) ⟶
    centralRow c (Syn.shift N) (Syn.shift u) (Syn.shift w) (var 0))

ipra_subst centralRow [Syn.shift_subst,Syn.subst_shift,subst_rationalEq,subst_inst2]
ipra_subst central [Syn.shift_subst,Syn.subst_shift,subst_centralRow]

theorem central_at (hc : Γ ⊢[PRAAx] central c N u w)
    (hi : Γ ⊢[PRAAx] lt i N) (hj : Γ ⊢[PRAAx] lt j N) :
    Γ ⊢[PRAAx] rationalEq (inst2 c (inst2 (permutation false) j (pairT i u)) w)
      (inst2 c (inst2 (permutation false) i (pairT j u)) w) := by
  ipra_specialize hc at i as row with [hi] using [central,subst_centralRow]
  ipra_elim row at j with [hj] using [centralRow,subst_rationalEq,subst_inst2]

theorem central_coefficient (hq : Γ ⊢[PRAAx] le two q) (hp : Γ ⊢[PRAAx] le two p)
    (hc : Γ ⊢[PRAAx] central c (total q p d f) (args q p d f) w)
    (hg : Γ ⊢[PRAAx] lt g (total q p d f)) (ht : Γ ⊢[PRAAx] lt t (total q p d f)) :
    let N := total q p d f
    let u := args q p d f
    Γ ⊢[PRAAx] rationalEq (cell (centralKernel c N u w) (inst2 (permutation true) t (pairT g u)) t)
      (inst2 c g w) := by
  intro N u
  let inv := fun a b => inst2 (permutation true) b (pairT a u)
  let mul := fun a b => inst2 (permutation false) b (pairT a u)
  let i := inv g t
  let b := inv i g
  have hi : Γ ⊢[PRAAx] lt i N := range_at _ _ _ _ (permutes_ranks hq hp hg).andE₂.andE₁ ht
  have pi := permutes_ranks hq hp hi
  have hb : Γ ⊢[PRAAx] lt b N := range_at _ _ _ _ pi.andE₂.andE₁ hg
  have prod : Γ ⊢[PRAAx] mul i b ≐ g := inverse_at _ _ _ _ _ pi.andE₂.andE₂.andE₂ hg
  have comp : Γ ⊢[PRAAx] i ≐ inv b (inv i t) :=
    (congrInst2 _ (.eqRefl t) (Common.congrPairT prod.eqSymm (.eqRefl u))).eqTrans
      (permutation_compose hq hp hi hb ht)
  have eq : Γ ⊢[PRAAx] mul b i ≐ inv i t :=
    (congrInst2 _ comp (.eqRefl (pairT b u))).eqTrans (inverse_at _ _ _ _ _
      (permutes_ranks hq hp hb).andE₂.andE₂.andE₂ (range_at _ _ _ _ pi.andE₂.andE₁ ht))
  refine rationalEq_trans (rationalEq_of_eq ((centralKernel_at c u w hi ht).eqTrans
    (congrInst2 c eq.eqSymm (.eqRefl w)))) ?_
  exact rationalEq_trans (central_at hc hb hi) (rationalEq_of_eq (congrInst2 c prod (.eqRefl w)))

theorem central_coefficients (hq : Γ ⊢[PRAAx] le two q) (hp : Γ ⊢[PRAAx] le two p)
    (hc : Γ ⊢[PRAAx] central c (total q p d f) (args q p d f) w) :
    let N := total q p d f
    let u := args q p d f
    Γ ⊢[PRAAx] coefficientLaw c (centralKernel c N u w) N u w := by
  dsimp only [coefficientLaw,coefficientRow]
  ipra_enter [hg,ht] with [hq,hp,hc] using [subst_rationalEq,subst_cell,subst_inst2,
    subst_central,subst_centralKernel,subst_total,subst_args]
  exact central_coefficient hq hp hc hg ht

/-- Left translation preserves any kernel that depends only on the relative position. -/
theorem central_laws (c : PTm 2) (d f w : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hp : Γ ⊢[PRAAx] le two p) :
    let N := total q p d f
    let u := args q p d f
    let D := action (permutation true)
    let x := data one N u
    Γ ⊢[PRAAx] preserves D (centralKernel c N u w) N (one*N) x ⋏
      leftAction D (permutation false) (permutation true) N (one*N) x u :=
  .andI (preserves_kernel (relativeBody c) one d f w hq hp) (regular_action one d f hq hp)

#print axioms central_laws
#print axioms centralKernel_at
#print axioms central_coefficient
#print axioms central_coefficients

end LeanProofs.IPRA.Analysis.RationalProjectedEnergy.Regular
