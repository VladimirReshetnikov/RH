import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.Reindexing.RationalBlockPermutation

/-! # Independent permutations of two finite coordinates

Use the quotient and remainder by the inner width to apply the
two permutations and recombine their outputs into a single index. -/

set_option autoImplicit false
set_option maxHeartbeats 450000

namespace LeanProofs.IPRA.Analysis.RationalPermutationSum

open_ipra
open GaussianRationalPermutationSum (boundedRange subst_boundedRange range_at
  inverseLaw subst_inverseLaw inverse_at)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {p q r s : PTm 2} {M N x y : PTm n}

def cartesian (p r : PTm 2) : PTm 2 :=
  let N := fstT (var 1)
  let xy := sndT (var 1)
  inst2 p (quo (var 0) N) (fstT xy)*N + inst2 r (rem (var 0) N) (sndT xy)

def cartesianData (N x y : PTm n) := pairT N (pairT x y)

ipra_subst cartesianData

theorem cartesian_at (p r : PTm 2) (i N x y : PTm n) :
    Γ ⊢[PRAAx] inst2 (cartesian p r) i (cartesianData N x y) ≐
      inst2 p (quo i N) x*N + inst2 r (rem i N) y := by
  change Γ ⊢[PRAAx] Syn.subst ![i,cartesianData N x y] (cartesian p r) ≐ _
  simp only [cartesian,PTm.subst_add,PTm.subst_mul,subst_ap2,subst_inst2,subst_fstT,subst_sndT,
    Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one]
  ipra_pair_simp using [cartesianData,subst_inst2,subst_ap2]

theorem cartesian_block (p r : PTm 2) (i x y : PTm n) {j : PTm n}
    (pos : Γ ⊢[PRAAx] le one N) (hj : Γ ⊢[PRAAx] lt j N) :
    Γ ⊢[PRAAx] inst2 (cartesian p r) (i*N+j) (cartesianData N x y) ≐
      inst2 p i x*N + inst2 r j y := by
  have qr := BlockSum.qr_block (i := i) (Common.pos_of_one_le pos) hj
  exact (cartesian_at _ _ _ _ _ _).eqTrans (congrAdd
    (congrMul (congrInst2 p qr.andE₁ (.eqRefl _)) (.eqRefl _)) (congrInst2 r qr.andE₂ (.eqRefl _)))

theorem cartesian_range (pos : Γ ⊢[PRAAx] le one N)
    (a : Γ ⊢[PRAAx] boundedRange p M x) (b : Γ ⊢[PRAAx] boundedRange r N y) :
    Γ ⊢[PRAAx] boundedRange (cartesian p r) (M*N) (cartesianData N x y) := by
  unfold boundedRange
  ipra_enter [hi] with [pos,a,b] using [subst_boundedRange,subst_inst2,subst_cartesianData]
  have hn := Common.pos_of_one_le pos
  have h := Division.quo_lt_of_lt_mul hn (lt_congr (.eqRefl _) (mul_comm _ _) hi)
  exact lt_congr (cartesian_at _ _ _ _ _ _).eqSymm (.eqRefl _)
    (Order.mul_add_lt_mul (range_at _ _ _ _ a h) (range_at _ _ _ _ b (div_mod_at hn).andE₂))

theorem cartesian_inverse (pos : Γ ⊢[PRAAx] le one N) (b : Γ ⊢[PRAAx] boundedRange r N y)
    (a' : Γ ⊢[PRAAx] inverseLaw p q M x) (b' : Γ ⊢[PRAAx] inverseLaw r s N y) :
    Γ ⊢[PRAAx] inverseLaw (cartesian p r) (cartesian q s) (M*N) (cartesianData N x y) := by
  unfold inverseLaw
  ipra_enter [hi] with [pos,b,a',b'] using [subst_boundedRange,subst_inverseLaw,subst_inst2,subst_cartesianData]
  have hn := Common.pos_of_one_le pos
  have h := Division.quo_lt_of_lt_mul hn (lt_congr (.eqRefl _) (mul_comm _ _) hi)
  have qr := div_mod_at (x := var 0) hn
  refine (congrInst2 _ (cartesian_at _ _ _ _ _ _) (.eqRefl _)).eqTrans ?_
  refine (cartesian_block _ _ _ _ _ pos (range_at _ _ _ _ b qr.andE₂)).eqTrans ?_
  exact (congrAdd ((congrMul (inverse_at _ _ _ _ _ a' h) (.eqRefl _)).eqTrans (mul_comm _ _))
    (inverse_at _ _ _ _ _ b' qr.andE₂)).eqTrans qr.andE₁.eqSymm

theorem cartesian_permutes (pos : Γ ⊢[PRAAx] le one N)
    (a : Γ ⊢[PRAAx] permutes p q M x) (b : Γ ⊢[PRAAx] permutes r s N y) :
    Γ ⊢[PRAAx] permutes (cartesian p r) (cartesian q s) (M*N) (cartesianData N x y) :=
  .andI (cartesian_range pos a.andE₁ b.andE₁)
    (.andI (cartesian_range pos a.andE₂.andE₁ b.andE₂.andE₁)
      (.andI (cartesian_inverse pos b.andE₁ a.andE₂.andE₂.andE₁ b.andE₂.andE₂.andE₁)
        (cartesian_inverse pos b.andE₂.andE₁ a.andE₂.andE₂.andE₂ b.andE₂.andE₂.andE₂)))

theorem permutes_identity (N w : PTm n) : Γ ⊢[PRAAx] permutes (var 0) (var 0) N w := by
  have a : Γ ⊢[PRAAx] boundedRange (var 0) N w := .allI (.impI Prf.hyp0)
  have b : Γ ⊢[PRAAx] inverseLaw (var 0) (var 0) N w := .allI (.impI (.eqRefl _))
  exact .andI a (.andI a (.andI b b))

#print axioms cartesian_permutes
#print axioms permutes_identity

end LeanProofs.IPRA.Analysis.RationalPermutationSum
