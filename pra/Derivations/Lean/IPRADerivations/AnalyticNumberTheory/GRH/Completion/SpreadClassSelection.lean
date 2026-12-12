import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadClassAction

/-! Pairing against a class function is unchanged by averaging
over any nonempty list of conjugations. The list may repeat an
element and need not be a subgroup. -/

set_option autoImplicit false
set_option maxHeartbeats 410000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadClassMass

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianRationalFiniteSum (sum sum_canonical subst_sum)
open GaussianRationalFubini (row rowFirst)
open GaussianRationalRiemannRefinement (constantBody constant_sum)
open SpreadClassPairing (term term_at orbit_at average central columns subst_fixed)
open SpreadGramError (inner subst_inner)
open TwistThetaFejerWeightedErrors (scaled_constant)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def pick (p r : PTm 2) : PTm 2 :=
  let z := sndT (var 1)
  inst2 p (var 0) (pairT (inst2 r (fstT (var 1)) z) z)

def selection (r : PTm 2) (H G x y : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift H) ⟶
    lt (inst2 r (var 0) (pairT (Syn.shift x) (Syn.shift y))) (Syn.shift G))

ipra_subst selection [Syn.subst_shift,Syn.shift_subst]

theorem pick_at (p r : PTm 2) (i j z : PTm n) :
    Γ ⊢[PRAAx] inst2 (pick p r) i (pairT j z) ≐ inst2 p i (pairT (inst2 r j z) z) := by
  change Γ ⊢[PRAAx] Syn.subst ![i,pairT j z] (pick p r) ≐ _
  simp only [pick,subst_inst2,subst_pairT,subst_fstT,subst_sndT,Syn.subst_var,
    Matrix.cons_val_zero,Matrix.cons_val_one]
  ipra_pair_simp using [subst_inst2]

theorem pick_row (X Y p r : PTm 2) (N j x y : PTm n) :
    Γ ⊢[PRAAx] row (term X Y (pick p r)) j N (pairT x y) ≐
      row (term X Y p) (inst2 r j (pairT x y)) N (pairT x y) := by
  ipra_qsum_congr [hi]
  refine (term_at _ _ _ _ _ _ _).eqTrans (Prf.eqTrans ?_ (term_at _ _ _ _ _ _ _).eqSymm)
  refine qmul_congr (.eqRefl _) ((orbit_at _ _ _ _ _ _).eqTrans ?_)
  exact (congrInst2 Y (pick_at _ _ _ _ _) (.eqRefl _)).eqTrans (orbit_at _ _ _ _ _ _).eqSymm

theorem central_at (X p q : PTm 2) (N G x y j : PTm n)
    (hc : Γ ⊢[PRAAx] central X p q N G x y) (hj : Γ ⊢[PRAAx] lt j G) :
    Γ ⊢[PRAAx] GaussianRationalPermutationSum.contract p q N (pairT j (pairT x y)) ⋏
      SpreadClassPairing.fixed X p N j x y := by
  ipra_elim hc at j with [hj] using [central,subst_fixed,GaussianRationalPermutationSum.subst_contract]

theorem selected_pair (X Y p q r : PTm 2) (N H G x y : PTm n)
    (hh : Γ ⊢[PRAAx] le one H) (sel : Γ ⊢[PRAAx] selection r H G x y)
    (hc : Γ ⊢[PRAAx] central X p q N G x y) :
    Γ ⊢[PRAAx] inner X (average Y (pick p r)) N x (args H x y) ≐ inner X Y N x y := by
  have rows : Γ ⊢[PRAAx] rowFirst (term X Y (pick p r)) H N (pairT x y) ≐
      sum constantBody H (inner X Y N x y) := by
    ipra_qsum_congr [hj] with [hc] using [subst_inner,SpreadClassPairing.subst_central]
    have held := central_at _ _ _ _ _ _ _ _ hc (sel.allOpen.wk.impE hj)
    exact (pick_row _ _ _ _ _ _ _ _).eqTrans
      (SpreadClassPairing.invariant _ _ _ _ _ _ _ _ held.andE₁ held.andE₂)
  have e := (GaussianRationalFubini.fubini _ _ _ _).eqSymm.eqTrans (rows.eqTrans (constant_sum _ _))
  exact (columns _ _ _ _ _ _ _).eqTrans ((qmul_congr (.eqRefl _) e).eqTrans
    (scaled_constant _ _ hh (sum_canonical _ _ _)))

#print axioms selected_pair

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadClassMass
