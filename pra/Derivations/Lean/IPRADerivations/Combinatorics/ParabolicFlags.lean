import IPRADerivations.Combinatorics.GaussianBinomial
import IPRADerivations.Foundations.PowerStaircase
import IPRADerivations.Foundations.BoundedReflection
import IPRADerivations.Core.LogicTactics
import IPRADerivations.Core.SumLemmas
import IPRADerivations.Core.SumTactics

/-! # Parabolic flag stabilizers, Gaussian `Q`-multinomials, and unsplit contingency rows in iPRA

General finite-group and `Q`-combinatorial identities for partial flags and two-flag
cell arrays (`single_place_packets.md`, §"Squarefree labels by pairs of flags" & items 2, 5),
formalized in iPRA with zero `GRH/` imports:

1. **Two-block parabolic staircase and `GL` order (`staircase_add`, `glOrder_add`)**:
   - `staircase Q (a + b) ≐ staircase Q a * staircase Q b * pw Q (a * b)`
   - `glOrder Q (a + b) ≐ (pw Q (a * b) * glOrder Q a * glOrder Q b) * qBinom Q (a + b) a`
2. **Arbitrary `s`-step flag compositions (`staircase_comp`, `qFactorial_comp`,
   `glOrder_parabolic`, `flag_cuspidal_identity_degree`)**:
   - `staircase Q (∑_{i < s} n_i) ≐ (∏_{i < s} staircase Q n_i) * pw Q (∑_{i < j < s} n_i n_j)`
   - `qFactorial Q (∑_{i < s} n_i) ≐ (∏_{i < s} qFactorial Q n_i) * qMultinomial N Q s x`
   - `glOrder Q (∑_{i < s} n_i) ≐ parabolicStabOrder N Q s x * qMultinomial N Q s x`
   - For positive step dimensions `n_i ≥ 1`:
     `qFactorial Q (∑_{i < s} n_i) ≐ compProdTorusOrder N Q s x *
       (compProdCuspidalOrigin N Q s x * qMultinomial N Q s x)`,
     and `glOrder Q (∑_{i < s} n_i) * compProdCuspidalOrigin N Q s x ≐
       parabolicStabOrder N Q s x * (compProdCuspidalOrigin N Q s x * qMultinomial N Q s x)`
     (the cleared identity `m_n ∏_i τ_{b_i}(1) = |Stab(ℱ)| · D_c` of `single_place_packets.md`).
3. **Contingency-row square decomposition and unsplit cell uniqueness (`sq_vecSum_decomp`,
   `vecOffDiag_ge_of_pair`, `unique_nonempty_cell_of_unsplit`)**:
   - `(∑_{j < c} A_j)² ≐ ∑_{j < c} A_j² + 2 · ∑_{j₁ < j₂ < c} A_{j₁} A_{j₂}`
   - Any two positive entries `j₁ < j₂ < c` force `∑_{j₁ < j₂ < c} A_{j₁} A_{j₂} ≥ A_{j₁} · A_{j₂} ≥ 1`,
     while when `∑_{j < c} A_j ≥ 1` and the off-diagonal sum vanishes, a unique cell `j₀ < c` carries
     the entire row sum `A_{j₀} ≐ ∑_{j < c} A_j` and all other cells vanish. -/

set_option autoImplicit false
set_option maxHeartbeats 800000

namespace LeanProofs.IPRA.Combinatorics.ParabolicFlags

open_ipra exports
open LeanProofs.IPRA.Combinatorics.GaussianBinomial
  (qFactorialFactors qFactorial subst_qFactorial qFactorial_zero qFactorial_congr qFactorial_last
   qDen qBinom subst_qBinom qBinom_add_mul)
open LeanProofs.IPRA.Foundations.PowerStaircase (powers staircase subst_staircase stair_succ)
open LeanProofs.IPRA.Foundations.BoundedReflection (allB exB wit ex_cases ex_elim ex_intro ex_none)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem absurd_one_zero {m : ℕ} {Δ : List (Fm PTm m)} (φ : Fm PTm m)
    (h : Δ ⊢[PRAAx] (one : PTm m) ≐ zero) : Δ ⊢[PRAAx] φ :=
  .botE φ (succ_ne_zero (a := zero) h)

private theorem qBinom_congr_local {Q m₁ m₂ k₁ k₂ : PTm n}
    (hm : Γ ⊢[PRAAx] m₁ ≐ m₂) (hk : Γ ⊢[PRAAx] k₁ ≐ k₂) :
    Γ ⊢[PRAAx] qBinom Q m₁ k₁ ≐ qBinom Q m₂ k₂ :=
  congrMul (Common.congrEqb (congrMonus hk hm) (.eqRefl zero))
    (congrAp2 quoF (qFactorial_congr (.eqRefl Q) hm)
      (congrMul (qFactorial_congr (.eqRefl Q) hk)
        (qFactorial_congr (.eqRefl Q) (congrMonus hm hk))))

/-! ## Two-block staircase and `GL` order factorization -/

theorem staircase_zero (Q : PTm n) : Γ ⊢[PRAAx] staircase Q zero ≐ one :=
  prod_zero powers Q

theorem staircase_congr {Q₁ Q₂ m₁ m₂ : PTm n}
    (hQ : Γ ⊢[PRAAx] Q₁ ≐ Q₂) (hm : Γ ⊢[PRAAx] m₁ ≐ m₂) :
    Γ ⊢[PRAAx] staircase Q₁ m₁ ≐ staircase Q₂ m₂ :=
  congrAp2 (prodF powers) hm hQ

/-- `staircase Q (a + b) ≐ staircase Q a * staircase Q b * pw Q (a * b)`. -/
theorem staircase_add (Q a b : PTm n) :
    Γ ⊢[PRAAx] staircase Q (a + b) ≐ staircase Q a * staircase Q b * pw Q (a * b) := by
  ipra_induct b using [subst_staircase, PTm.subst_add, PTm.subst_mul, pw, subst_ap2]
  · refine (staircase_congr (.eqRefl Q) (add_zero a)).eqTrans ?_
    have hmul0 : Γ ⊢[PRAAx] pw Q (a * zero) ≐ one :=
      (congrAp2 powF (mul_zero a) (.eqRefl Q)).eqTrans (pw_zero Q)
    have hrhs : Γ ⊢[PRAAx] staircase Q a * staircase Q zero * pw Q (a * zero) ≐ staircase Q a :=
      (congrMul (congrMul (.eqRefl _) (staircase_zero Q)) hmul0).eqTrans
        ((Common.mul_one_right _).eqTrans (Common.mul_one_right _))
    exact hrhs.eqSymm
  · ipra_step [ih] using [subst_staircase, PTm.subst_add, PTm.subst_mul, pw, subst_ap2]
    ipra_scope b' sh Δ shifting [Q, a]
    have hL : Δ ⊢[PRAAx] staircase Q' (a' + succ b') ≐
        (staircase Q' a' * staircase Q' b' * pw Q' (a' * b')) * pw Q' (a' + b') :=
      (staircase_congr (.eqRefl Q') (add_succ a' b')).eqTrans
        ((stair_succ Q' (a' + b')).eqTrans (congrMul ih (.eqRefl _)))
    have hR : Δ ⊢[PRAAx] staircase Q' a' * staircase Q' (succ b') * pw Q' (a' * succ b') ≐
        staircase Q' a' * (staircase Q' b' * pw Q' b') * pw Q' (a' * succ b') :=
      congrMul (congrMul (.eqRefl _) (stair_succ Q' b')) (.eqRefl _)
    refine hL.eqTrans (.eqTrans ?_ hR.eqSymm)
    ipra_pow_eq

/-- Formal `GL_m(𝔽_Q)` order `Q^{m(m−1)/2} ∏_{j=1}^m (Q^j − 1)`. -/
def glOrder (Q m : PTm n) : PTm n := staircase Q m * qFactorial Q m

ipra_subst glOrder [PTm.subst_mul, subst_staircase, subst_qFactorial]

theorem glOrder_zero (Q : PTm n) : Γ ⊢[PRAAx] glOrder Q zero ≐ one :=
  (congrMul (staircase_zero Q) (qFactorial_zero Q)).eqTrans (one_mul one)

theorem glOrder_congr {Q₁ Q₂ m₁ m₂ : PTm n}
    (hQ : Γ ⊢[PRAAx] Q₁ ≐ Q₂) (hm : Γ ⊢[PRAAx] m₁ ≐ m₂) :
    Γ ⊢[PRAAx] glOrder Q₁ m₁ ≐ glOrder Q₂ m₂ :=
  congrMul (staircase_congr hQ hm) (qFactorial_congr hQ hm)

/-- Two-block parabolic decomposition:
`|GL_{a+b}(𝔽_Q)| = (Q^{ab} |GL_a(𝔽_Q)| |GL_b(𝔽_Q)|) · [a + b choose a]_Q`. -/
theorem glOrder_add {Q a b : PTm n} (hQ : Γ ⊢[PRAAx] le one Q) :
    Γ ⊢[PRAAx] glOrder Q (a + b) ≐
      (pw Q (a * b) * glOrder Q a * glOrder Q b) * qBinom Q (a + b) a := by
  unfold glOrder
  refine (congrMul (staircase_add Q a b) (qBinom_add_mul hQ a b).eqSymm).eqTrans ?_
  ipra_ring

/-! ## Multi-step parabolic flag compositions -/

/-- Partial composition sum `∑_{i < s} N(i, x)`. -/
def compSum (N : PTm 2) (s x : PTm n) : PTm n := ap2 (sumF N) s x

/-- Step `j ↦ (∑_{i < j} N(i, x)) · N(j, x)` for the strict upper block dimension. -/
def upperAreaStep (N : PTm 2) : PTm 2 :=
  ap2 (sumF N) (var 0) (var 1) * inst2 N (var 0) (var 1)

/-- Strict upper parabolic area `∑_{i < j < s} N(i, x) · N(j, x)`. -/
def upperArea (N : PTm 2) (s x : PTm n) : PTm n :=
  ap2 (sumF (upperAreaStep N)) s x

theorem upperAreaStep_at (N : PTm 2) (j x : PTm n) :
    Γ ⊢[PRAAx] inst2 (upperAreaStep N) j x ≐ compSum N j x * inst2 N j x := by
  ipra_eval [upperAreaStep, compSum, subst_inst2]

def compStairBody (N : PTm 2) : PTm 2 :=
  staircase (fstT (var 1)) (inst2 N (var 0) (sndT (var 1)))

def compProdStaircase (N : PTm 2) (Q s x : PTm n) : PTm n :=
  ap2 (prodF (compStairBody N)) s (pairT Q x)

def compQFactBody (N : PTm 2) : PTm 2 :=
  qFactorial (fstT (var 1)) (inst2 N (var 0) (sndT (var 1)))

def compProdQFactorial (N : PTm 2) (Q s x : PTm n) : PTm n :=
  ap2 (prodF (compQFactBody N)) s (pairT Q x)

def compGLBody (N : PTm 2) : PTm 2 :=
  glOrder (fstT (var 1)) (inst2 N (var 0) (sndT (var 1)))

def compProdGLOrder (N : PTm 2) (Q s x : PTm n) : PTm n :=
  ap2 (prodF (compGLBody N)) s (pairT Q x)

def qMultinomialBody (N : PTm 2) : PTm 2 :=
  qBinom (fstT (var 1))
    (ap2 (sumF N) (succ (var 0)) (sndT (var 1)))
    (inst2 N (var 0) (sndT (var 1)))

/-- Gaussian `Q`-multinomial coefficient `∏_{j < s} [∑_{i ≤ j} n_i choose n_j]_Q`,
counting partial flags of step dimensions `(n_0, …, n_{s−1})` over `𝔽_Q`. -/
def qMultinomial (N : PTm 2) (Q s x : PTm n) : PTm n :=
  ap2 (prodF (qMultinomialBody N)) s (pairT Q x)

/-- Parabolic flag stabilizer order `Q^{∑_{i < j} n_i n_j} ∏_{i < s} |GL_{n_i}(𝔽_Q)|`. -/
def parabolicStabOrder (N : PTm 2) (Q s x : PTm n) : PTm n :=
  pw Q (upperArea N s x) * compProdGLOrder N Q s x

theorem compStairBody_at (N : PTm 2) (Q x j : PTm n) :
    Γ ⊢[PRAAx] inst2 (compStairBody N) j (pairT Q x) ≐ staircase Q (inst2 N j x) := by
  refine Prf.eqTrans ?_ (staircase_congr (.eqRefl Q) (congrInst2 N (.eqRefl j) (snd_pair Q x)))
  show Γ ⊢[PRAAx] inst2 (compStairBody N) j (pairT Q x) ≐
    staircase Q (Syn.subst ![j, sndT (pairT Q x)] N)
  ipra_eval [compStairBody, subst_staircase]

theorem compQFactBody_at (N : PTm 2) (Q x j : PTm n) :
    Γ ⊢[PRAAx] inst2 (compQFactBody N) j (pairT Q x) ≐ qFactorial Q (inst2 N j x) := by
  refine Prf.eqTrans ?_ (qFactorial_congr (.eqRefl Q) (congrInst2 N (.eqRefl j) (snd_pair Q x)))
  show Γ ⊢[PRAAx] inst2 (compQFactBody N) j (pairT Q x) ≐
    qFactorial Q (Syn.subst ![j, sndT (pairT Q x)] N)
  ipra_eval [compQFactBody, subst_qFactorial]

theorem compGLBody_at (N : PTm 2) (Q x j : PTm n) :
    Γ ⊢[PRAAx] inst2 (compGLBody N) j (pairT Q x) ≐ glOrder Q (inst2 N j x) := by
  refine Prf.eqTrans ?_ (glOrder_congr (.eqRefl Q) (congrInst2 N (.eqRefl j) (snd_pair Q x)))
  show Γ ⊢[PRAAx] inst2 (compGLBody N) j (pairT Q x) ≐
    glOrder Q (Syn.subst ![j, sndT (pairT Q x)] N)
  ipra_eval [compGLBody, subst_glOrder]

theorem qMultinomialBody_at (N : PTm 2) (Q x j : PTm n) :
    Γ ⊢[PRAAx] inst2 (qMultinomialBody N) j (pairT Q x) ≐
      qBinom Q (compSum N (succ j) x) (inst2 N j x) := by
  refine Prf.eqTrans ?_
    (qBinom_congr_local
      (congrAp2 (sumF N) (.eqRefl (succ j)) (snd_pair Q x))
      (congrInst2 N (.eqRefl j) (snd_pair Q x)))
  show Γ ⊢[PRAAx] inst2 (qMultinomialBody N) j (pairT Q x) ≐
    qBinom Q (ap2 (sumF N) (succ j) (sndT (pairT Q x))) (Syn.subst ![j, sndT (pairT Q x)] N)
  ipra_eval [qMultinomialBody, subst_qBinom]

/-- Multi-step staircase factorization:
`staircase Q (∑_{i < s} n_i) ≐ (∏_{i < s} staircase Q n_i) * Q^{∑_{i < j < s} n_i n_j}`. -/
theorem staircase_comp (N : PTm 2) (Q s x : PTm n) :
    Γ ⊢[PRAAx] staircase Q (compSum N s x) ≐
      compProdStaircase N Q s x * pw Q (upperArea N s x) := by
  unfold compSum compProdStaircase upperArea
  ipra_induct s using [subst_staircase, subst_ap2, pw, subst_pairT]
  · exact ((staircase_congr (.eqRefl Q) (sum_zero N x)).eqTrans (staircase_zero Q)).eqTrans
      ((congrMul (prod_zero (compStairBody N) (pairT Q x))
        ((congrAp2 powF (sum_zero (upperAreaStep N) x) (.eqRefl Q)).eqTrans (pw_zero Q))).eqTrans
        (one_mul one)).eqSymm
  · ipra_step [ih] using [subst_staircase, subst_ap2, pw, subst_pairT]
    ipra_scope j sh Δ shifting [Q, x]
    have hsum := sum_succ (Γ := Δ) N j x'
    have harea : Δ ⊢[PRAAx] ap2 (sumF (upperAreaStep N)) (succ j) x' ≐
        ap2 (sumF (upperAreaStep N)) j x' + ap2 (sumF N) j x' * inst2 N j x' :=
      (sum_succ (upperAreaStep N) j x').eqTrans
        (congrAdd (.eqRefl _) (upperAreaStep_at N j x'))
    have hprod : Δ ⊢[PRAAx] ap2 (prodF (compStairBody N)) (succ j) (pairT Q' x') ≐
        ap2 (prodF (compStairBody N)) j (pairT Q' x') * staircase Q' (inst2 N j x') :=
      (prod_succ (compStairBody N) j (pairT Q' x')).eqTrans
        (congrMul (.eqRefl _) (compStairBody_at N Q' x' j))
    have hL : Δ ⊢[PRAAx] staircase Q' (ap2 (sumF N) (succ j) x') ≐
        (ap2 (prodF (compStairBody N)) j (pairT Q' x') * pw Q' (ap2 (sumF (upperAreaStep N)) j x')) *
          staircase Q' (inst2 N j x') * pw Q' (ap2 (sumF N) j x' * inst2 N j x') :=
      (staircase_congr (.eqRefl Q') hsum).eqTrans
        ((staircase_add Q' (ap2 (sumF N) j x') (inst2 N j x')).eqTrans
          (congrMul (congrMul ih (.eqRefl _)) (.eqRefl _)))
    have hR : Δ ⊢[PRAAx] ap2 (prodF (compStairBody N)) (succ j) (pairT Q' x') *
        pw Q' (ap2 (sumF (upperAreaStep N)) (succ j) x') ≐
        (ap2 (prodF (compStairBody N)) j (pairT Q' x') * staircase Q' (inst2 N j x')) *
          (pw Q' (ap2 (sumF (upperAreaStep N)) j x') * pw Q' (ap2 (sumF N) j x' * inst2 N j x')) :=
      congrMul hprod ((congrAp2 powF harea (.eqRefl Q')).eqTrans (pw_add Q' _ _))
    refine hL.eqTrans (.eqTrans ?_ hR.eqSymm)
    ipra_ring

/-- Multi-step `Q`-factorial multinomial factorization:
`qFactorial Q (∑_{i < s} n_i) ≐ (∏_{i < s} qFactorial Q n_i) * qMultinomial N Q s x`. -/
theorem qFactorial_comp (N : PTm 2) {Q : PTm n} (s x : PTm n)
    (hQ : Γ ⊢[PRAAx] le one Q) :
    Γ ⊢[PRAAx] qFactorial Q (compSum N s x) ≐
      compProdQFactorial N Q s x * qMultinomial N Q s x := by
  unfold compSum compProdQFactorial qMultinomial
  ipra_induct s using [subst_qFactorial, subst_ap2, subst_pairT]
  · exact ((qFactorial_congr (.eqRefl Q) (sum_zero N x)).eqTrans (qFactorial_zero Q)).eqTrans
      ((congrMul (prod_zero (compQFactBody N) (pairT Q x))
        (prod_zero (qMultinomialBody N) (pairT Q x))).eqTrans (one_mul one)).eqSymm
  · ipra_step [ih] with [hQ] using [subst_qFactorial, subst_ap2, subst_pairT]
    ipra_scope j sh Δ shifting [Q, x]
    have hsum := sum_succ (Γ := Δ) N j x'
    have hbin : Δ ⊢[PRAAx] qFactorial Q' (ap2 (sumF N) (succ j) x') ≐
        qFactorial Q' (inst2 N j x') * qFactorial Q' (ap2 (sumF N) j x') *
          qBinom Q' (ap2 (sumF N) (succ j) x') (inst2 N j x') := by
      have hcomm := hsum.eqTrans (add_comm (ap2 (sumF N) j x') (inst2 N j x'))
      exact (qFactorial_congr (.eqRefl Q') hcomm).eqTrans
        ((qBinom_add_mul hQ (inst2 N j x') (ap2 (sumF N) j x')).eqSymm.eqTrans
          (congrMul (.eqRefl _) (qBinom_congr_local hcomm.eqSymm (.eqRefl _))))
    have hL := hbin.eqTrans (congrMul (congrMul (.eqRefl _) ih) (.eqRefl _))
    have hP : Δ ⊢[PRAAx] ap2 (prodF (compQFactBody N)) (succ j) (pairT Q' x') ≐
        ap2 (prodF (compQFactBody N)) j (pairT Q' x') * qFactorial Q' (inst2 N j x') :=
      (prod_succ (compQFactBody N) j (pairT Q' x')).eqTrans
        (congrMul (.eqRefl _) (compQFactBody_at N Q' x' j))
    have hM : Δ ⊢[PRAAx] ap2 (prodF (qMultinomialBody N)) (succ j) (pairT Q' x') ≐
        ap2 (prodF (qMultinomialBody N)) j (pairT Q' x') *
          qBinom Q' (ap2 (sumF N) (succ j) x') (inst2 N j x') :=
      (prod_succ (qMultinomialBody N) j (pairT Q' x')).eqTrans
        (congrMul (.eqRefl _) (qMultinomialBody_at N Q' x' j))
    refine hL.eqTrans (.eqTrans ?_ (congrMul hP hM).eqSymm)
    dsimp only [j, Q', x', sh, Syn.shift]
    ipra_ring

/-- Product of `glOrder Q n_i` across `s` steps equals the product of staircases times
the product of `Q`-factorials. -/
theorem compProdGLOrder_split (N : PTm 2) (Q s x : PTm n) :
    Γ ⊢[PRAAx] compProdGLOrder N Q s x ≐
      compProdStaircase N Q s x * compProdQFactorial N Q s x := by
  unfold compProdGLOrder compProdStaircase compProdQFactorial
  ipra_induct s using [subst_ap2, subst_pairT]
  · exact (prod_zero _ _).eqTrans
      ((congrMul (prod_zero _ _) (prod_zero _ _)).eqTrans (one_mul one)).eqSymm
  · ipra_step [ih] using [subst_ap2, subst_pairT]
    ipra_scope j sh Δ shifting [Q, x]
    have hL : Δ ⊢[PRAAx] ap2 (prodF (compGLBody N)) (succ j) (pairT Q' x') ≐
        (ap2 (prodF (compStairBody N)) j (pairT Q' x') *
          ap2 (prodF (compQFactBody N)) j (pairT Q' x')) *
        (staircase Q' (inst2 N j x') * qFactorial Q' (inst2 N j x')) :=
      (prod_succ (compGLBody N) j (pairT Q' x')).eqTrans
        (congrMul ih (compGLBody_at N Q' x' j))
    have hS := (prod_succ (Γ := Δ) (compStairBody N) j (pairT Q' x')).eqTrans
      (congrMul (.eqRefl _) (compStairBody_at N Q' x' j))
    have hF := (prod_succ (Γ := Δ) (compQFactBody N) j (pairT Q' x')).eqTrans
      (congrMul (.eqRefl _) (compQFactBody_at N Q' x' j))
    refine hL.eqTrans (.eqTrans ?_ (congrMul hS hF).eqSymm)
    ipra_ring

/-- Parabolic orbit-stabilizer identity for arbitrary `s`-step flags:
`|GL_{∑ n_i}(𝔽_Q)| = |Stab(ℱ)| · qMultinomial N Q s x`. -/
theorem glOrder_parabolic (N : PTm 2) {Q : PTm n} (s x : PTm n)
    (hQ : Γ ⊢[PRAAx] le one Q) :
    Γ ⊢[PRAAx] glOrder Q (compSum N s x) ≐
      parabolicStabOrder N Q s x * qMultinomial N Q s x := by
  unfold glOrder parabolicStabOrder
  have hL := congrMul (staircase_comp (Γ := Γ) N Q s x) (qFactorial_comp N s x hQ)
  have hR := congrMul (congrMul (Prf.eqRefl (Γ := Γ) (pw Q (upperArea N s x)))
    (compProdGLOrder_split (Γ := Γ) N Q s x)) (.eqRefl (qMultinomial N Q s x))
  refine hL.eqTrans (.eqTrans ?_ hR.eqSymm)
  ipra_ring

/-! ## Cuspidal origin and Green character degree identity `Ξ_c(1) = D_c` -/

def compCuspidalBody (N : PTm 2) : PTm 2 :=
  qFactorial (fstT (var 1)) (pred (inst2 N (var 0) (sndT (var 1))))

/-- Product `∏_{i < s} ∏_{j=1}^{n_i − 1} (Q^j − 1) = ∏_{i < s} τ_{b_i}(1)`. -/
def compProdCuspidalOrigin (N : PTm 2) (Q s x : PTm n) : PTm n :=
  ap2 (prodF (compCuspidalBody N)) s (pairT Q x)

def compTorusBody (N : PTm 2) : PTm 2 :=
  monus (pw (fstT (var 1)) (inst2 N (var 0) (sndT (var 1)))) one

/-- Product `∏_{i < s} (Q^{n_i} − 1)` of maximal torus orders. -/
def compProdTorusOrder (N : PTm 2) (Q s x : PTm n) : PTm n :=
  ap2 (prodF (compTorusBody N)) s (pairT Q x)

theorem compCuspidalBody_at (N : PTm 2) (Q x j : PTm n) :
    Γ ⊢[PRAAx] inst2 (compCuspidalBody N) j (pairT Q x) ≐
      qFactorial Q (pred (inst2 N j x)) := by
  refine Prf.eqTrans ?_
    (qFactorial_congr (.eqRefl Q) (congrPred (congrInst2 N (.eqRefl j) (snd_pair Q x))))
  show Γ ⊢[PRAAx] inst2 (compCuspidalBody N) j (pairT Q x) ≐
    qFactorial Q (pred (Syn.subst ![j, sndT (pairT Q x)] N))
  ipra_eval [compCuspidalBody, subst_qFactorial]

theorem compTorusBody_at (N : PTm 2) (Q x j : PTm n) :
    Γ ⊢[PRAAx] inst2 (compTorusBody N) j (pairT Q x) ≐
      monus (pw Q (inst2 N j x)) one := by
  refine Prf.eqTrans ?_
    (congrMonus (congrAp2 powF (congrInst2 N (.eqRefl j) (snd_pair Q x)) (.eqRefl Q)) (.eqRefl one))
  show Γ ⊢[PRAAx] inst2 (compTorusBody N) j (pairT Q x) ≐
    monus (pw Q (Syn.subst ![j, sndT (pairT Q x)] N)) one
  ipra_eval [compTorusBody]

/-- When every step dimension satisfies `n_i ≥ 1`, `∏_{i < s} qFactorial Q n_i` splits as
`(∏_{i < s} qFactorial Q (n_i − 1)) · (∏_{i < s} (Q^{n_i} − 1))`. -/
theorem compProdQFactorial_split (N : PTm 2) {Q s x : PTm n}
    (hpos : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift s) ⟶
      le one (inst2 N (var 0) (Syn.shift x)))) :
    Γ ⊢[PRAAx] compProdQFactorial N Q s x ≐
      compProdCuspidalOrigin N Q s x * compProdTorusOrder N Q s x := by
  unfold compProdQFactorial compProdCuspidalOrigin compProdTorusOrder
  ipra_induct_upto s using [subst_ap2, subst_pairT]
  · exact (prod_zero _ _).eqTrans
      ((congrMul (prod_zero _ _) (prod_zero _ _)).eqTrans (one_mul one)).eqSymm
  · ipra_step [ih, hj] using [subst_ap2, subst_pairT]
    ipra_scope j sh Δ shifting [Q, x]
    have hnj : Δ ⊢[PRAAx] le one (inst2 N j x') := hpos.allOpen.wk.wk.impE hj
    have hlast : Δ ⊢[PRAAx] qFactorial Q' (inst2 N j x') ≐
        qFactorial Q' (pred (inst2 N j x')) * monus (pw Q' (inst2 N j x')) one :=
      qFactorial_last hnj
    have hL : Δ ⊢[PRAAx] ap2 (prodF (compQFactBody N)) (succ j) (pairT Q' x') ≐
        (ap2 (prodF (compCuspidalBody N)) j (pairT Q' x') *
          ap2 (prodF (compTorusBody N)) j (pairT Q' x')) *
        (qFactorial Q' (pred (inst2 N j x')) * monus (pw Q' (inst2 N j x')) one) :=
      (prod_succ (compQFactBody N) j (pairT Q' x')).eqTrans
        (congrMul ih ((compQFactBody_at N Q' x' j).eqTrans hlast))
    have hC := (prod_succ (Γ := Δ) (compCuspidalBody N) j (pairT Q' x')).eqTrans
      (congrMul (.eqRefl _) (compCuspidalBody_at N Q' x' j))
    have hT := (prod_succ (Γ := Δ) (compTorusBody N) j (pairT Q' x')).eqTrans
      (congrMul (.eqRefl _) (compTorusBody_at N Q' x' j))
    refine hL.eqTrans (.eqTrans ?_ (congrMul hC hT).eqSymm)
    ipra_ring

/-- Exact cleared Green flag-character identity at the identity element
(`single_place_packets.md`, equations (167)–(171)):
for positive step dimensions `n_i ≥ 1` summing to `n = compSum N s x`, setting
`D_c = compProdCuspidalOrigin N Q s x * qMultinomial N Q s x`,
1. `qFactorial Q n ≐ compProdTorusOrder N Q s x * D_c`, and
2. `glOrder Q n * compProdCuspidalOrigin N Q s x ≐ parabolicStabOrder N Q s x * D_c`. -/
theorem flag_cuspidal_identity_degree (N : PTm 2) {Q s x : PTm n}
    (hQ : Γ ⊢[PRAAx] le one Q)
    (hpos : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift s) ⟶
      le one (inst2 N (var 0) (Syn.shift x)))) :
    let Dc := compProdCuspidalOrigin N Q s x * qMultinomial N Q s x
    Γ ⊢[PRAAx]
      (qFactorial Q (compSum N s x) ≐ compProdTorusOrder N Q s x * Dc) ⋏
      (glOrder Q (compSum N s x) * compProdCuspidalOrigin N Q s x ≐
        parabolicStabOrder N Q s x * Dc) := by
  intro Dc
  have hqF : Γ ⊢[PRAAx] qFactorial Q (compSum N s x) ≐ compProdTorusOrder N Q s x * Dc := by
    refine (qFactorial_comp N s x hQ).eqTrans
      ((congrMul (compProdQFactorial_split N hpos) (.eqRefl _)).eqTrans ?_)
    dsimp only [Dc]
    ipra_ring
  have hgl : Γ ⊢[PRAAx] glOrder Q (compSum N s x) * compProdCuspidalOrigin N Q s x ≐
      parabolicStabOrder N Q s x * Dc := by
    refine (congrMul (glOrder_parabolic N s x hQ) (.eqRefl _)).eqTrans ?_
    dsimp only [Dc]
    ipra_ring
  exact .andI hqF hgl

/-! ## Contingency-row square decomposition and unsplit cell characterization -/

/-- Row sum `∑_{j < c} A(j, x)`. -/
def vecSum (A : PTm 2) (c x : PTm n) : PTm n := ap2 (sumF A) c x

def vecSqBody (A : PTm 2) : PTm 2 := inst2 A (var 0) (var 1) * inst2 A (var 0) (var 1)

/-- Sum of squared cell dimensions `∑_{j < c} A(j, x)²`. -/
def vecSqSum (A : PTm 2) (c x : PTm n) : PTm n := ap2 (sumF (vecSqBody A)) c x

def vecOffDiagBody (A : PTm 2) : PTm 2 :=
  ap2 (sumF A) (var 0) (var 1) * inst2 A (var 0) (var 1)

/-- Strict upper-pair cell product sum `∑_{j₁ < j₂ < c} A(j₁, x) · A(j₂, x)`, counting
rectangular off-diagonal block area within a split row or column. -/
def vecOffDiag (A : PTm 2) (c x : PTm n) : PTm n := ap2 (sumF (vecOffDiagBody A)) c x

theorem vecSqBody_at (A : PTm 2) (j x : PTm n) :
    Γ ⊢[PRAAx] inst2 (vecSqBody A) j x ≐ inst2 A j x * inst2 A j x := by
  ipra_eval [vecSqBody, subst_inst2]

theorem vecOffDiagBody_at (A : PTm 2) (j x : PTm n) :
    Γ ⊢[PRAAx] inst2 (vecOffDiagBody A) j x ≐ vecSum A j x * inst2 A j x := by
  ipra_eval [vecOffDiagBody, vecSum, subst_inst2]

/-- Exact diagonal / off-diagonal decomposition of a squared contingency row sum:
`(∑_{j < c} A_j)² ≐ ∑_{j < c} A_j² + 2 · ∑_{j₁ < j₂ < c} A_{j₁} A_{j₂}`. -/
theorem sq_vecSum_decomp (A : PTm 2) (c x : PTm n) :
    Γ ⊢[PRAAx] vecSum A c x * vecSum A c x ≐
      vecSqSum A c x + two * vecOffDiag A c x := by
  unfold vecSum vecSqSum vecOffDiag
  ipra_induct c using [PTm.subst_mul, PTm.subst_add, subst_ap2]
  · exact ((congrMul (sum_zero A x) (sum_zero A x)).eqTrans (zero_mul zero)).eqTrans
      ((congrAdd (sum_zero (vecSqBody A) x)
        ((congrMul (.eqRefl two) (sum_zero (vecOffDiagBody A) x)).eqTrans (mul_zero two))).eqTrans
        (add_zero zero)).eqSymm
  · ipra_step [ih] using [PTm.subst_mul, PTm.subst_add, subst_ap2]
    ipra_scope j sh Δ shifting [x]
    let S := ap2 (sumF A) j x'
    let a := inst2 A j x'
    have hsum := sum_succ (Γ := Δ) A j x'
    have hsq : Δ ⊢[PRAAx] ap2 (sumF (vecSqBody A)) (succ j) x' ≐
        ap2 (sumF (vecSqBody A)) j x' + a * a :=
      (sum_succ (vecSqBody A) j x').eqTrans (congrAdd (.eqRefl _) (vecSqBody_at A j x'))
    have hoff : Δ ⊢[PRAAx] ap2 (sumF (vecOffDiagBody A)) (succ j) x' ≐
        ap2 (sumF (vecOffDiagBody A)) j x' + S * a :=
      (sum_succ (vecOffDiagBody A) j x').eqTrans
        (congrAdd (.eqRefl _) (vecOffDiagBody_at A j x'))
    have hexpand : Δ ⊢[PRAAx] (S + a) * (S + a) ≐ S * S + a * a + two * (S * a) := by
      dsimp only [two, PTm.num, one]
      ipra_ring
    have hL := (congrMul hsum hsum).eqTrans
      (hexpand.eqTrans (congrAdd (congrAdd ih (.eqRefl (a * a))) (.eqRefl (two * (S * a)))))
    have hR := congrAdd hsq (congrMul (.eqRefl two) hoff)
    refine hL.eqTrans (.eqTrans ?_ hR.eqSymm)
    dsimp only [j, x', sh, Syn.shift, S, a]
    ipra_ring

/-- Any two positive entries `j₁ < j₂ < c` (`A_{j₁} ≥ 1`, `A_{j₂} ≥ 1`) contribute positive
off-diagonal block area `vecOffDiag A c x ≥ A_{j₁} * A_{j₂} ≥ 1`. -/
theorem vecOffDiag_ge_of_pair (A : PTm 2) {c x j₁ j₂ : PTm n}
    (h12 : Γ ⊢[PRAAx] lt j₁ j₂) (h2c : Γ ⊢[PRAAx] lt j₂ c) :
    Γ ⊢[PRAAx] le (inst2 A j₁ x * inst2 A j₂ x) (vecOffDiag A c x) := by
  have hterm1 : Γ ⊢[PRAAx] le (inst2 A j₁ x) (vecSum A j₂ x) :=
    term_le_sum A h12
  have hterm2 : Γ ⊢[PRAAx] le (inst2 (vecOffDiagBody A) j₂ x) (vecOffDiag A c x) :=
    term_le_sum (vecOffDiagBody A) h2c
  exact le_trans
    (le_congr (.eqRefl _) (vecOffDiagBody_at A j₂ x).eqSymm
      (mul_le_mul_right (inst2 A j₂ x) hterm1))
    hterm2

/-- Least column index `< c` carrying a nonzero cell in `A(·, x)`. -/
def firstNonemptyCell (A : PTm 2) (c x : PTm n) : PTm n := wit A c x

private theorem vecSqSum_le_mul_of_le (A : PTm 2) {c m x v : PTm n}
    (hm : Γ ⊢[PRAAx] le m c)
    (hpoint : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift c) ⟶
      le (inst2 (vecSqBody A) (var 0) (Syn.shift x))
        (inst2 A (var 0) (Syn.shift x) * Syn.shift v))) :
    Γ ⊢[PRAAx] le (vecSqSum A m x) (vecSum A m x * v) := by
  unfold vecSqSum vecSum
  ipra_induct_upto m using [subst_ap2, PTm.subst_mul]
  · exact le_congr (sum_zero _ _).eqSymm
      ((congrMul (sum_zero _ _) (.eqRefl _)).eqTrans (zero_mul _)).eqSymm (le_refl zero)
  · ipra_step [ih, hk] with [hm] using [subst_ap2, PTm.subst_mul]
    ipra_scope k sh Δ shifting [x, v]
    have hkc := lt_of_lt_of_le hk hm
    have hpk : Δ ⊢[PRAAx] le (inst2 (vecSqBody A) k x') (inst2 A k x' * v') :=
      hpoint.allOpen.wk.wk.impE hkc
    have hL := sum_succ (Γ := Δ) (vecSqBody A) k x'
    have hR := (congrMul (sum_succ (Γ := Δ) A k x') (.eqRefl v')).eqTrans
      (add_mul (ap2 (sumF A) k x') (inst2 A k x') v')
    exact le_congr hL.eqSymm hR.eqSymm (Common.add_le_add ih hpk)

/-- Unsplit row theorem (`single_place_packets.md`, lines 185–189):
if a contingency row has positive total dimension `vecSum A c x ≥ 1` and zero off-diagonal
block area `vecOffDiag A c x ≐ zero` (equivalently `vecSqSum A c x ≐ (vecSum A c x)²`),
then `j₀ = firstNonemptyCell A c x` satisfies `j₀ < c`, every other cell `j ≠ j₀` (`j < c`)
vanishes (`inst2 A j x ≐ zero`), and `inst2 A j₀ x ≐ vecSum A c x`. -/
theorem unique_nonempty_cell_of_unsplit (A : PTm 2) {c x : PTm n}
    (hpos : Γ ⊢[PRAAx] le one (vecSum A c x))
    (hunsplit : Γ ⊢[PRAAx] vecOffDiag A c x ≐ zero) :
    let j₀ := firstNonemptyCell A c x
    Γ ⊢[PRAAx] lt j₀ c ⋏
      (inst2 A j₀ x ≐ vecSum A c x) ⋏
      Fm.all (lt (var 0) (Syn.shift c) ⟶
        neg (var 0 ≐ Syn.shift j₀) ⟶
        inst2 A (var 0) (Syn.shift x) ≐ zero) := by
  intro j₀
  have hex1 : Γ ⊢[PRAAx] exB A c x ≐ one := by
    ipra_cases (ex_cases A c x) as [hz, ho] with [hpos]
    · have hall0 : (exB A c x ≐ zero) :: Γ ⊢[PRAAx] vecSum A c x ≐ zero := by
        refine (SumTactics.sum_const_of A c zero x ?_).eqTrans (mul_zero c)
        ipra_enter [hj] with [hz] using [exB, allB, subst_ap2, subst_inst2]
        exact ex_none A hz hj
      exact absurd_one_zero _
        (le_antisymm (le_congr (.eqRefl one) hall0 hpos) (zero_le one))
    · exact ho
  have hwit := ex_elim A hex1
  have hj₀_lt : Γ ⊢[PRAAx] lt j₀ c := hwit.andE₁
  have hj₀_pos : Γ ⊢[PRAAx] le one (inst2 A j₀ x) :=
    OrderTactics.one_le_of_ne_zero hwit.andE₂
  have hother : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift c) ⟶
      neg (var 0 ≐ Syn.shift j₀) ⟶ inst2 A (var 0) (Syn.shift x) ≐ zero) := by
    ipra_enter [hj_lt, hj_ne] with [hunsplit, hj₀_lt, hj₀_pos]
      using [vecOffDiag, subst_ap2, subst_inst2, firstNonemptyCell, wit, Search.mu]
    ipra_scope j sh Δ shifting [c, x, j₀]
    ipra_cases (zero_or_succ (inst2 A j x')) as [hz, hsucc]
      with [hunsplit, hj₀_lt, hj₀_pos, hj_lt, hj_ne]
    · exact hz
    · have hj_pos : _ ⊢[PRAAx] le one (inst2 A j x') :=
        le_congr (.eqRefl one) hsucc.eqSymm (Common.one_le_succ _)
      ipra_cases (lt_or_le j j₀') as [hlt, hge]
        with [hunsplit, hj₀_lt, hj₀_pos, hj_lt, hj_ne, hj_pos]
      · have hprod_pos := Common.one_le_mul _ _ hj_pos hj₀_pos
        have hle0 := le_congr (.eqRefl one) hunsplit
          (le_trans hprod_pos (vecOffDiag_ge_of_pair A hlt hj₀_lt))
        exact absurd_one_zero _ (le_antisymm hle0 (zero_le one))
      · have hgt : _ ⊢[PRAAx] lt j₀' j :=
          Order.lt_of_le_of_ne hge (.impI (hj_ne.wk.impE Prf.hyp0.eqSymm))
        have hprod_pos := Common.one_le_mul _ _ hj₀_pos hj_pos
        have hle0 := le_congr (.eqRefl one) hunsplit
          (le_trans hprod_pos (vecOffDiag_ge_of_pair A hgt hj_lt))
        exact absurd_one_zero _ (le_antisymm hle0 (zero_le one))
  have hsingle : Γ ⊢[PRAAx] vecSum A c x ≐ inst2 A j₀ x := by
    refine le_antisymm ?_ (term_le_sum A hj₀_lt)
    have hsq_eq : Γ ⊢[PRAAx] vecSum A c x * vecSum A c x ≐ vecSqSum A c x :=
      (sq_vecSum_decomp A c x).eqTrans
        ((congrAdd (.eqRefl _) ((congrMul (.eqRefl two) hunsplit).eqTrans (mul_zero two))).eqTrans
          (add_zero _))
    have hpoint : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift c) ⟶
        le (inst2 (vecSqBody A) (var 0) (Syn.shift x))
          (inst2 A (var 0) (Syn.shift x) * Syn.shift (inst2 A j₀ x))) := by
      ipra_enter [hj] using [subst_inst2, PTm.subst_mul]
      ipra_scope j sh Δ shifting [c, x, j₀]
      have hother_j : Δ ⊢[PRAAx] neg (j ≐ j₀') ⟶ inst2 A j x' ≐ zero :=
        hother.allOpen.wk.impE hj
      ipra_cases (eq_or_ne j j₀') as [heq, hne] with [hother_j]
      · have hAeq : _ ⊢[PRAAx] inst2 A j x' ≐ inst2 A j₀' x' := congrInst2 A heq (.eqRefl x')
        have h1 := (vecSqBody_at (Γ := _) A j x').eqTrans (congrMul (.eqRefl _) hAeq)
        exact le_congr h1.eqSymm (.eqRefl _) (le_refl _)
      · have hz : _ ⊢[PRAAx] inst2 A j x' ≐ zero := hother_j.impE hne
        have h1 := (vecSqBody_at (Γ := _) A j x').eqTrans
          ((congrMul hz (.eqRefl _)).eqTrans (zero_mul _))
        exact le_congr h1.eqSymm (.eqRefl _) (zero_le _)
    have hsq_le := vecSqSum_le_mul_of_le A (le_refl c) hpoint
    exact Common.mul_cancel_le hpos (le_congr hsq_eq.eqSymm (.eqRefl _) hsq_le)
  exact .andI hj₀_lt (.andI hsingle.eqSymm hother)

#print axioms staircase_add
#print axioms glOrder_add
#print axioms staircase_comp
#print axioms qFactorial_comp
#print axioms compProdGLOrder_split
#print axioms glOrder_parabolic
#print axioms compProdQFactorial_split
#print axioms flag_cuspidal_identity_degree
#print axioms sq_vecSum_decomp
#print axioms vecOffDiag_ge_of_pair
#print axioms unique_nonempty_cell_of_unsplit

end LeanProofs.IPRA.Combinatorics.ParabolicFlags
