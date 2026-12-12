import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadClassRepack

/-! The squared norm of the mean character equals the average
correlation of the original character with its conjugates. -/

set_option autoImplicit false
set_option maxHeartbeats 420000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadClassMass

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianRationalConjugation (point_congr)
open GaussianRationalPermutationSum (contract)
open SpreadClassPairing (central fixed average average_pair meanEnergy reverse)
open SpreadGramError (inner mixed_at)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def constantOnClasses (Y p : PTm 2) (N g G x y : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift N) ⟶
    let z := args (Syn.shift G) (Syn.shift x) (Syn.shift y)
    let a := pairT (Syn.shift g) (pairT (Syn.shift x) (Syn.shift y))
    inst2 (average Y p) (inst2 p (var 0) a) z ≐ inst2 (average Y p) (var 0) z)

def invariant (Y p q : PTm 2) (N G x y : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift G) ⟶
    contract p q (Syn.shift N) (pairT (var 0) (pairT (Syn.shift x) (Syn.shift y))) ⋏
    constantOnClasses Y p (Syn.shift N) (var 0) (Syn.shift G) (Syn.shift x) (Syn.shift y))

ipra_subst constantOnClasses [Syn.subst_shift,Syn.shift_subst]
ipra_subst invariant [Syn.subst_shift,Syn.shift_subst]

theorem fixed_mean (Y p : PTm 2) (N g G x y : PTm n)
    (h : Γ ⊢[PRAAx] constantOnClasses Y p N g G x y) :
    Γ ⊢[PRAAx] fixed (average Y p) (repack p) N g (args G x y) y := by
  unfold fixed
  ipra_enter [hi] using [subst_args]
  exact (congrInst2 _ (repack_at _ _ _ _ _ _ _) (.eqRefl _)).eqTrans (h.allOpen.wk.impE hi)

theorem class_mean (Y p q : PTm 2) (N G x y : PTm n)
    (h : Γ ⊢[PRAAx] invariant Y p q N G x y) :
    Γ ⊢[PRAAx] central (average Y p) (repack p) (repack q) N G (args G x y) y := by
  unfold central
  ipra_enter [hg] using [subst_args,GaussianRationalPermutationSum.subst_contract,
    SpreadClassPairing.subst_fixed]
  have a := h.allOpen.wk.impE hg
  exact .andI (permutation _ _ _ _ _ _ _ _ a.andE₁) (fixed_mean _ _ _ _ _ _ _ a.andE₂)

def matchesAt (X Y : PTm 2) (N x y : PTm n) : Fm PTm n := .all
  (lt (var 0) (Syn.shift N) ⟶ inst2 X (var 0) (Syn.shift x) ≐ inst2 Y (var 0) (Syn.shift y))

theorem inner_eq (X Y Z T : PTm 2) (N x y z t : PTm n)
    (a : Γ ⊢[PRAAx] matchesAt X Z N x z) (b : Γ ⊢[PRAAx] matchesAt Y T N y t) :
    Γ ⊢[PRAAx] inner X Y N x y ≐ inner Z T N z t := by
  refine GaussianRationalFiniteSum.sum_congr_bounded _ _ _ _ _ ?_
  ipra_enter [hi]
  exact (mixed_at _ _ _ _ _).eqTrans
    ((qmul_congr (point_congr (a.allOpen.wk.impE hi)) (b.allOpen.wk.impE hi)).eqTrans
      (mixed_at _ _ _ _ _).eqSymm)

theorem same_mean (Y p : PTm 2) (N G x y : PTm n) :
    Γ ⊢[PRAAx] matchesAt (average Y p) (average Y (repack p)) N (args G x y) (args G (args G x y) y) := by
  unfold matchesAt
  ipra_enter [hi] using [subst_args]
  exact (mean_at _ _ _ _ _ _).eqSymm

theorem projection (Y p q : PTm 2) (N G x y : PTm n)
    (hg : Γ ⊢[PRAAx] le one G) (h : Γ ⊢[PRAAx] invariant Y p q N G x y) :
    Γ ⊢[PRAAx] meanEnergy Y p N G x y ≐ inner (average Y p) Y N (args G x y) y := by
  refine Prf.eqTrans ?_ (average_pair _ _ _ _ _ _ _ _ hg (class_mean Y p q N G x y h))
  exact inner_eq _ _ _ _ _ _ _ _ _ (.allI (.impI (.eqRefl _))) (same_mean Y p N G x y)

theorem paired (Y p q : PTm 2) (N G x y : PTm n)
    (hg : Γ ⊢[PRAAx] le one G) (h : Γ ⊢[PRAAx] invariant Y p q N G x y) :
    Γ ⊢[PRAAx] meanEnergy Y p N G x y ≐ inner Y (average Y p) N y (args G x y) := by
  let A := average Y p
  let z := args G x y
  exact (reverse A A N z z).eqSymm.eqTrans ((point_congr (projection Y p q N G x y hg h)).eqTrans
    (reverse A Y N z y))

#print axioms paired

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadClassMass
