import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Convolution.Multiplicative
import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Totient.EulerProduct
import IPRADerivations.Foundations.RectangularProduct
import IPRADerivations.Foundations.SingleIndexSums
import IPRADerivations.Core.EvalTactics
import IPRADerivations.Core.SumLemmas
import IPRADerivations.Core.Reindex

/-!
# Transport and products of complete residue sums

For coprime positive moduli `m` and `N`, `crt_transport` reindexes a
complete sum by the permutation `j ↦ j mod m + m * (j mod N)`. The map
and the summand read separate parameters from one pair. The range and
fiber counts come from `Multiplicative`.

Flattening the resulting rectangle gives `CrtProductSum.sum_product`.
Taking its first factor to be the indicator of one residue class gives
`crt_fiber_sum`. Each fiber reads every residue modulo `N` exactly once.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH

open_ipra
open LeanProofs.IPRA.Foundations.SingleIndexSums (single_sum)

section

variable {k : Nat} {Γ : List (Fm PTm k)}

/-! ## Pair parameters -/

theorem ct_ff (a b c : PTm k) : Γ ⊢[PRAAx] fstT (fstT (pairT (pairT a b) c)) ≐ a :=
  Prf.fstE (fst_pair _ _)

theorem ct_sf (a b c : PTm k) : Γ ⊢[PRAAx] sndT (fstT (pairT (pairT a b) c)) ≐ b :=
  Prf.sndE (fst_pair _ _)

theorem ct_fs (a b c : PTm k) : Γ ⊢[PRAAx] fstT (sndT (pairT a (pairT b c))) ≐ b :=
  Prf.fstE (snd_pair _ _)

theorem ct_ss (a b c : PTm k) : Γ ⊢[PRAAx] sndT (sndT (pairT a (pairT b c))) ≐ c :=
  Prf.sndE (snd_pair _ _)

theorem ct_eqb_comm (a b : PTm k) : Γ ⊢[PRAAx] eqb a b ≐ eqb b a :=
  AnalyticNumberTheory.EulerProduct.eqb_comm' a b

/-- Read the map's parameter from the first component. -/
def fstS (S : PTm 2) : PTm 2 := PairedSum.fstB S
/-- Read the summand's parameter from the second component. -/
def sndS (G : PTm 2) : PTm 2 := PairedSum.sndB G

theorem inst2_fstS (S : PTm 2) (i x : PTm k) : inst2 (fstS S) i x = inst2 S i (fstT x) :=
  PairedSum.inst2_fstB S i x

theorem inst2_sndS (G : PTm 2) (i x : PTm k) : inst2 (sndS G) i x = inst2 G i (sndT x) :=
  PairedSum.inst2_sndB G i x

/-- `F(fst w, snd w)`, a body that ignores its index: over `0 = r`, `1 = w`. -/
def cstK (F : PTm 2) : PTm 2 := Syn.subst ![fstT (var 1), sndT (var 1)] F

theorem inst2_cstK (F : PTm 2) (r w : PTm k) : inst2 (cstK F) r w = inst2 F (fstT w) (sndT w) := by
  change Syn.subst ![r,w] (cstK F) = _
  simp only [cstK,subst_reindex2,subst_fstT,subst_sndT,Syn.subst_var,Matrix.cons_val_one, Matrix.cons_val_zero]

/-- A body over `(j, p, x)` that ignores `p`. -/
theorem inst3_drop (G : PTm 2) (j p x : PTm k) : inst3 (Syn.subst ![var 0, var 2] G) j p x = inst2 G j x :=
  inst3_ignore_parameter _ _ _ _

/-! ## Transport along the CRT map -/

/-- `G(σ(k), z)` with `σ(k) = k mod m + m (k mod N)`, read at `(k, ⟨⟨m, N⟩, z⟩)`. -/
def crtB (G : PTm 2) : PTm 2 := Permutation.FS (sndS G) (fstS Multiplicative.crtS)

theorem crt_sig_at (j m N z : PTm k) :
    Γ ⊢[PRAAx] inst2 (fstS Multiplicative.crtS) j (pairT (pairT m N) z) ≐ rem j m + m * rem j N := by
  rw [inst2_fstS]
  exact (congrInst2 Multiplicative.crtS (.eqRefl j) (fst_pair _ _)).eqTrans (Multiplicative.sig_eq j)

/-- The reading of the transported body: `crtB G (k, ⟨⟨m, N⟩, z⟩) = G(k mod m + m (k mod N), z)`. -/
theorem crtB_at (G : PTm 2) (j m N z : PTm k) :
    Γ ⊢[PRAAx] inst2 (crtB G) j (pairT (pairT m N) z) ≐ inst2 G (rem j m + m * rem j N) z := by
  rw [crtB, Permutation.inst2_FS, inst2_sndS]
  exact congrInst2 G (crt_sig_at j m N z) (snd_pair (pairT m N) z)

/-- The fiber count of `fstS crtS` at `⟨⟨m, N⟩, z⟩` is the count `Multiplicative.crtC m N j`. -/
theorem crt_count (m N z j : PTm k) :
    Γ ⊢[PRAAx] ap3 (sum2F (Permutation.mB (fstS Multiplicative.crtS))) (m * N) j (pairT (pairT m N) z) ≐
      Multiplicative.crtC m N j := by
  refine sum2_congr_bounded _ _ _ _ _ _ _ (.allI (.impI ?_))
  simp only [Permutation.inst3_mB, shift_pairT, inst2_fstS]
  exact Common.congrEqb (congrInst2 Multiplicative.crtS (.eqRefl _) (fst_pair _ _)) (.eqRefl _)

/-- `σ` maps `[0, mN)` into `[0, mN)`. -/
theorem crt_range {m N : PTm k} (hm : Γ ⊢[PRAAx] m ≐ succ (pred m)) (hN : Γ ⊢[PRAAx] N ≐ succ (pred N))
    (z : PTm k) : Γ ⊢[PRAAx] Permutation.rangeAll (fstS Multiplicative.crtS) (m * N) (pairT (pairT m N) z) := by
  refine .allI ?_
  simp only [shift_pairT, SumPhi.shift_mul']
  exact lt_congr (crt_sig_at (var 0) _ _ _).eqSymm (.eqRefl _)
    (Multiplicative.sig_lt (Common.pos_shift hm) (Common.pos_shift hN) (var 0))

section Transport

variable {m N : PTm k} (hm : Γ ⊢[PRAAx] m ≐ succ (pred m)) (hN : Γ ⊢[PRAAx] N ≐ succ (pred N))
  (hc : Γ ⊢[PRAAx] gcd m N ≐ one)
include hm hN hc

/-- `Σ_{k<mN} G(k mod m + m (k mod N), z) = Σ_{j<mN} G(j, z)` for coprime `m, N ≥ 1`. -/
theorem crt_transport (G : PTm 2) (z : PTm k) :
    Γ ⊢[PRAAx] ap2 (sumF (crtB G)) (m * N) (pairT (pairT m N) z) ≐ ap2 (sumF G) (m * N) z := by
  refine (SumPhi.sum_permute (f := sndS G) (crt_range hm hN z) (.allI (.impI ?_))).eqTrans ?_
  · simp only [shift_pairT, SumPhi.shift_mul']
    exact (crt_count _ _ _ _).eqTrans
      (Multiplicative.count_one (Common.pos_shift hm).wk (Common.pos_shift hN).wk
        (AnalyticNumberTheory.Euler.shift_cop hc).wk Prf.hyp0)
  refine sum_congr_bounded (sndS G) G (pairT (pairT m N) z) z (m * N) (.allI (.impI ?_))
  rw [shift_pairT, inst2_sndS]
  exact congrInst2 G (.eqRefl _) (snd_pair _ _)

end Transport

/-- `σ(j) = Q (j mod d) + j mod Q` gives `σ(j) mod Q = j mod Q` and `σ(j) div Q = j mod d`. -/
theorem crt_sig_rq {Q : PTm k} (hQ : Γ ⊢[PRAAx] Q ≐ succ (pred Q)) (j d : PTm k) :
    Γ ⊢[PRAAx] (rem (rem j Q + Q * rem j d) Q ≐ rem j Q) ⋏ (quo (rem j Q + Q * rem j d) Q ≐ rem j d) := by
  have hz : Γ ⊢[PRAAx] rem j Q + Q * rem j d ≐ Q * rem j d + rem j Q := add_comm _ _
  have hr : Γ ⊢[PRAAx] lt (rem j Q) Q := Multiplicative.rem_lt' hQ j
  exact .andI (Multiplicative.rem_eq' hQ hz hr) (Totient.quo_eq hQ hz hr)

end

/-! ## Products of residue sums -/

namespace CrtProductSum

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The product of two residue bodies, with parameter `⟨⟨m,N⟩,⟨x,y⟩⟩`. -/
def productBody (f g : PTm 2) : PTm 2 :=
  inst2 f (rem (var 0) (fstT (fstT (var 1)))) (fstT (sndT (var 1))) *
    inst2 g (rem (var 0) (sndT (fstT (var 1)))) (sndT (sndT (var 1)))

theorem product_body_at (f g : PTm 2) (i m N x y : PTm n) :
    Γ ⊢[PRAAx] inst2 (productBody f g) i (pairT (pairT m N) (pairT x y)) ≐
      inst2 f (rem i m) x * inst2 g (rem i N) y := by
  ipra_eval! [productBody,rem]

/-- The complete residue sum of two separated factors equals the product of their sums. -/
theorem sum_product (f g : PTm 2) (m N x y : PTm n)
    (hm : Γ ⊢[PRAAx] m ≐ succ (pred m)) (hN : Γ ⊢[PRAAx] N ≐ succ (pred N))
    (coprime : Γ ⊢[PRAAx] gcd m N ≐ one) :
    Γ ⊢[PRAAx] ap2 (sumF (productBody f g)) (m*N) (pairT (pairT m N) (pairT x y)) ≐
      ap2 (sumF f) m x * ap2 (sumF g) N y := by
  let row := rectangularBody f g
  let data := pairT (pairT m N) (pairT x y)
  let flattenedData := pairT m (pairT x y)
  refine (sum_congr_bounded (productBody f g) (crtB (BlockSum.flatB row)) data
    (pairT (pairT m N) flattenedData) (m*N) ?_).eqTrans ?_
  · ipra_enter [_hi] with [hm] using [row, data, flattenedData]
    let i : PTm (n+1) := var 0
    let M := Syn.shift m
    let L := Syn.shift N
    let X := Syn.shift x
    let Y := Syn.shift y
    let j := rem i M + M * rem i L
    have digits := crt_sig_rq hm i L
    ipra_rw [product_body_at f g i M L X Y,
      crtB_at (BlockSum.flatB row) i M L (pairT M (pairT X Y)),
      BlockSum.flat_at row j M (pairT X Y),
      rectangular_body_at f g (quo j M) (rem j M) X Y, digits.andE₁, digits.andE₂]
  · ipra_rw [crt_transport hm hN coprime (BlockSum.flatB row) flattenedData, mul_comm m N]
    exact sum_flat_product f g m N x y hm

#print axioms sum_product
#print axioms sum_flat_product

end CrtProductSum

/-! ## A single residue class -/

variable {k : Nat} {Γ : List (Fm PTm k)}

private def classBit : PTm 2 := eqb (var 0) (var 1)

private theorem classBit_at (i g : PTm k) : inst2 classBit i g = eqb i g := by
  simp only [classBit,inst2,subst_eqb,Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one]

private theorem classBit_sum {Q g : PTm k} (hg : Γ ⊢[PRAAx] lt g Q) :
    Γ ⊢[PRAAx] ap2 (sumF classBit) Q g ≐ one := by
  refine single_sum classBit Q g one g hg ?_
  ipra_enter [_hi]
  rw [classBit_at]
  exact (ct_eqb_comm _ _).eqTrans (Common.mul_one_right _).eqSymm

/-- The twist `[n mod Q = g] · F(n mod d, y)` with parameter `⟨⟨Q, d⟩, ⟨g, y⟩⟩`. -/
def twistB (F : PTm 2) : PTm 2 := CrtProductSum.productBody classBit F

theorem inst2_twistB (F : PTm 2) (i w : PTm k) :
    inst2 (twistB F) i w =
      eqb (rem i (fstT (fstT w))) (fstT (sndT w)) * inst2 F (rem i (sndT (fstT w))) (sndT (sndT w)) := by
  change Syn.subst ![i,w] (twistB F) = _
  simp only [twistB,CrtProductSum.productBody,PTm.subst_mul,subst_inst2,subst_fstT,subst_sndT,
    rem,subst_ap2,Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one]
  rw [classBit_at]

theorem twistB_at (F : PTm 2) (i Q d g y : PTm k) :
    Γ ⊢[PRAAx] inst2 (twistB F) i (pairT (pairT Q d) (pairT g y)) ≐ eqb (rem i Q) g * inst2 F (rem i d) y := by
  rw [← classBit_at]
  exact CrtProductSum.product_body_at classBit F i Q d g y

/-- Every residue class modulo `Q` sees a complete sum modulo `d`. -/
theorem crt_fiber_sum (F : PTm 2) {Q d g : PTm k} (y : PTm k) (hQ : Γ ⊢[PRAAx] Q ≐ succ (pred Q))
    (hd : Γ ⊢[PRAAx] d ≐ succ (pred d)) (hc : Γ ⊢[PRAAx] gcd Q d ≐ one) (hg : Γ ⊢[PRAAx] lt g Q) :
    Γ ⊢[PRAAx] ap2 (sumF (twistB F)) (Q * d) (pairT (pairT Q d) (pairT g y)) ≐ ap2 (sumF F) d y := by
  exact (CrtProductSum.sum_product classBit F Q d g y hQ hd hc).eqTrans
    ((congrMul (classBit_sum hg) (.eqRefl _)).eqTrans (one_mul _))

#print axioms crt_transport
#print axioms crt_fiber_sum

end LeanProofs.IPRA.AnalyticNumberTheory.GRH
