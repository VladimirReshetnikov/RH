import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborSlotRead

/-! Obtain the actual turn and its inverse from the computed
automorphism list. The width of a live record already implies that
its orientation is a valid index in that list. In particular the
turn is defined before the final reverse tag is calculated. -/

set_option autoImplicit false
set_option maxHeartbeats 290000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborRankWeights.Program

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianPolynomialDeterminantTerms (subst_cell)
open GaussianRationalRightMapRank (rightMap subst_rightMap)
open GaussianTranslatedNonconstant (subst_recode recode_eq)
open SpreadOrthogonalProjector (product_canonical)
open SpreadNeighborIdentity (normal subst_normal)
open SpreadNeighborLattice (isometry subst_isometry)
open SpreadNeighborAutomorphismList (symmetry order_at symmetry_at)
open SpreadNeighborIsometrySearch (witness subst_witness)
open SpreadNeighborIsometryList (selected)
open SpreadNeighborShellProgram (parameters)
open SpreadNeighborAtlas (live orientation)
open SpreadNeighborDenominator (at_class priced)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def turnMatrix (A : Program) (j r z : PTm n) :=
  inst2 (symmetry A.params A.base.forms A.base.size) r (pairT j z)

def turnInverse (A : Program) (j r z : PTm n) :=
  witness A.base.forms (inst1 A.params.forms z) (inst1 A.base.size z)
    (inst1 A.params.limit z) (pairT j z) (pairT j z) (A.turnMatrix j r z)

ipra_subst turnMatrix
ipra_subst turnInverse [subst_witness,subst_turnMatrix,subst_inst1]

variable {A : Program} {seed : PTm 1} {j r z d y x i J : PTm n}

theorem product_normal (X Y N : PTm n) : Γ ⊢[PRAAx] normal (rightMap X Y N N N) N := by
  ipra_enter [hi,hj] using [subst_rightMap,subst_cell,subst_recode]
  exact recode_eq _ (product_canonical _ _ _ _ _ _ _ hi hj)

theorem turn_info (h : Γ ⊢[PRAAx] lt r (inst2 A.orders j z)) :
    Γ ⊢[PRAAx] normal (A.turnMatrix j r z) (inst1 A.base.size z) ⋏
      isometry A.base.forms (inst1 A.params.forms z) (inst1 A.base.size z)
        (pairT j z) (pairT j z) (A.turnMatrix j r z) (A.turnInverse j r z) := by
  have a : Γ ⊢[PRAAx] parameters A.params A.base.size (inst1 A.params.forms z)
      (inst1 A.base.size z) (inst1 A.params.limit z) z :=
    .andI (.eqRefl _) (.andI (.eqRefl _) (.eqRefl _))
  have b := selected (lt_congr (.eqRefl _) (order_at A.base.forms j a) h)
  refine .andI ?_ (SpreadNeighborAutomorphismList.automorphism a h)
  unfold turnMatrix
  ipra_rw [symmetry_at A.base.forms j r a] using [subst_normal]
  ipra_rw [← b.andE₁] using [subst_normal]
  exact product_normal _ _ _

theorem turn_range (k : Γ ⊢[PRAAx] le one (inst1 A.install.den y))
    (u : Γ ⊢[PRAAx] priced A.install.orders A.install.weights J (inst1 A.install.den y)
      (inst1 previous y))
    (a : Γ ⊢[PRAAx] lt (inst2 A.install.base.complement d y) J)
    (h : Γ ⊢[PRAAx] live A.install.atlas.atlas d y) :
    Γ ⊢[PRAAx] lt (orientation d) (inst2 A.install.orders (inst2 A.install.base.complement d y)
      (inst1 previous y)) := by
  have m := (at_class u a).andE₂
  have z := Common.pos_of_one_le (OrderTactics.one_le_of_mul_left (le_congr (.eqRefl _) m.eqSymm k))
  have w := (width_at A.base.complement A.install.source d y).eqTrans z.eqSymm
  exact AlgebraTactics.mul_cancel_lt (lt_congr (congrMul w (.eqRefl _)) m.eqSymm h.andE₂.andE₂.andE₂)

theorem slot_range (f : Γ ⊢[PRAAx] (A.sized seed).frames x)
    (ht : Γ ⊢[PRAAx] lt (succ i) (inst1 A.height x))
    (h : Γ ⊢[PRAAx] live (A.descend seed).install.atlas.atlas d (pairT (succ i) x)) :
    let C := (A.descend seed).install
    let j := inst2 C.base.complement d (pairT (succ i) x)
    Γ ⊢[PRAAx] lt (orientation d) (inst2 C.orders j (pairT i x)) := by
  have hi : Γ ⊢[PRAAx] lt i (inst1 (A.sized seed).height x) := le_trans (le_succ_self _) ht
  have g : Γ ⊢[PRAAx] (A.sized seed).level (pairT i x) := by
    ipra_elim f at i with [hi] using [subst_level]
  have b : Γ ⊢[PRAAx] (A.descend seed).install.frames x := compact_frames f
  have p := turn_range (A := A.descend seed) (denominator_positive (succ i) b)
    (adjacent b ht).andE₁ (assigned ht g h).andE₁ h
  ipra_rw [previous_at] at p
  exact p

#print axioms turn_info
#print axioms slot_range

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborRankWeights.Program
