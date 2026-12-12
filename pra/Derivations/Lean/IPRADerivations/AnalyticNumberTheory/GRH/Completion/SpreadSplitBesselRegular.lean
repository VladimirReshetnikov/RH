import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadSplitBesselDualSum

/-! The regular operator is indexed by a group with identity
at zero. Left translation by g is the permutation p, inverted
by q. Right translation moves column zero to the inverse column. -/

set_option autoImplicit false
set_option maxHeartbeats 185000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit.Bessel

open_ipra exports
open SpreadSingular (survivors subst_survivors)
open SpreadDualVolume (dimension matrices subst_dimension subst_matrices)
open LeanProofs.IPRA.Analysis
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalHorner (qmul subst_qmul)
open GaussianRationalConjugation (point subst_point point_congr)
open GaussianRationalMatrixFiniteSums (scalarDot scalar_body_at subst_scalarData)
open GaussianRationalRightMapRank (rightMap subst_rightMap right_map_cell)
open GaussianRationalSyntheticDivision (qmul_congr)
open SpreadClassPairing (combination subst_combination entries combination_at)
open SpreadGramError (subst_inner)
open SpreadMatrixTrace (same subst_same read)
open SpreadOrthogonalProjector (adjoint subst_adjoint adjoint_at gram subst_gram)
open SpreadMatrixTrace (chain pre post assoc flip reverse_product star)
open SpreadProjectionPairing (orthogonal)
open GaussianRationalNaturalScale (naturalPoint subst_naturalPoint natural_point_mul)
open GaussianRationalConjugation (point_mul)
open SpreadGramError (real_natural)
open SpreadRamifiedBudget (accuracy)
open GaussianRationalConjugationFiniteOperations (point_sum point_body_at)
open GaussianRationalPermutationSum (contract subst_contract range_at)
open SpreadGramError (mixedTerm)
open SpreadOrthogonalProjector (product_canonical)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def motion (p q D : PTm 2) (G M z y g : PTm n) : Fm PTm n :=
  contract p q G (pairT g z) ⋏
  .all (lt (var 0) (Syn.shift G) ⟶
    let L := Syn.shift M
    let h := inst2 p (var 0) (pairT (Syn.shift g) (Syn.shift z))
    same (rightMap (adjoint (inst2 D (Syn.shift g) (Syn.shift y)) L L) (inst2 D h (Syn.shift y))
      L L L) (inst2 D (var 0) (Syn.shift y)) L L)

def match_column (p inv : PTm 2) (G P z g : PTm n) : Fm PTm n := .all
  (lt (var 0) (Syn.shift G) ⟶
    let h := inst2 p (var 0) (pairT (Syn.shift g) (Syn.shift z))
    cell (Syn.shift P) h zero ≐ cell (Syn.shift P) (Syn.shift g) (inst2 inv (var 0) (Syn.shift z)))

def regular_row (p q inv D : PTm 2) (G P M z y g : PTm n) :=
  let k := inst2 inv g z
  motion p q D G M z y g ⋏ lt k G ⋏ cell P zero k ≐ cell P g zero ⋏ match_column p inv G P z g

def regular (p q inv D : PTm 2) (G P M z y : PTm n) : Fm PTm n := .all
  (lt (var 0) (Syn.shift G) ⟶
    regular_row p q inv D (Syn.shift G) (Syn.shift P) (Syn.shift M) (Syn.shift z) (Syn.shift y) (var 0))

ipra_subst motion [Syn.subst_shift,Syn.shift_subst]
ipra_subst match_column [Syn.subst_shift,Syn.shift_subst]
ipra_subst regular_row
ipra_subst regular [Syn.subst_shift,Syn.shift_subst]

theorem regular_at {p q inv D : PTm 2} {G P M z y g : PTm n}
    (h : Γ ⊢[PRAAx] regular p q inv D G P M z y) (hg : Γ ⊢[PRAAx] lt g G) :
    Γ ⊢[PRAAx] regular_row p q inv D G P M z y g := by
  ipra_elim h at g with [hg] using [regular,subst_regular_row]

theorem motion_at {p q D : PTm 2} {G M z y g k : PTm n}
    (h : Γ ⊢[PRAAx] motion p q D G M z y g) (hk : Γ ⊢[PRAAx] lt k G) :
    let a := inst2 p k (pairT g z)
    Γ ⊢[PRAAx] same (rightMap (adjoint (inst2 D g y) M M) (inst2 D a y) M M M) (inst2 D k y) M M := by
  intro a
  have e := h.andE₂
  ipra_elim e at k with [hk] using [subst_same,subst_adjoint,subst_rightMap]

theorem match_at {p inv : PTm 2} {G P z g k : PTm n}
    (h : Γ ⊢[PRAAx] match_column p inv G P z g) (hk : Γ ⊢[PRAAx] lt k G) :
    Γ ⊢[PRAAx] cell P (inst2 p k (pairT g z)) zero ≐ cell P g (inst2 inv k z) := by
  ipra_elim h at k with [hk] using [match_column,subst_cell]

#print axioms regular_at
#print axioms motion_at
#print axioms match_at

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit.Bessel
