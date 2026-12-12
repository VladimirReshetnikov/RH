import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadInducedIdentity
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadTranslatedUnitary

/-! A table with orthonormal rows identifies a stable subspace
with its coordinates. The compressed operator is again an isometry
and applying the coordinate map commutes with translation. -/

set_option autoImplicit false
set_option maxHeartbeats 340000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadInducedAction

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalRightMapRank (rightMap subst_rightMap)
open GaussianRationalRightInverseRank (identityCells subst_identityCells)
open GaussianRationalHorner (canonical_congr)
open GaussianRationalConjugation (point_canonical)
open GaussianTranslatedNonconstant (recode_eq)
open SpreadMatrixTrace (same subst_same row chain pre post flip assoc reverse_product)
open SpreadOrthogonalProjector (adjoint subst_adjoint adjoint_at gram subst_gram)
open SpreadProjectionPairing (orthogonal)
open SpreadMatrixCompression (rowGram subst_rowGram row_star column_star expansion)
open SpreadTranslatedUnitary (isometry moved_gram)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def coisometry (R L M : PTm n) := identityCells (rowGram R L M) L

def commutes (U P M : PTm n) :=
  same (rightMap U P M M M) (rightMap P U M M M) M M

def induced (R U L M : PTm n) :=
  rightMap R (rightMap U (adjoint R L M) M M L) L M L

ipra_subst coisometry
ipra_subst commutes
ipra_subst induced

theorem same_self (A M N : PTm n) : Γ ⊢[PRAAx] same A A M N :=
  .allI (.impI (.allI (.impI (.eqRefl _))))

theorem right_adjoint (R L M : PTm n) (hr : Γ ⊢[PRAAx] coisometry R L M) :
    let B := adjoint R L M
    Γ ⊢[PRAAx] same (rightMap B (rowGram R L M) M L L) B M L := by
  intro B
  unfold same
  ipra_enter [hi] with [hr] using [B,subst_rowGram,subst_coisometry,subst_adjoint,subst_rightMap]
  unfold row
  ipra_enter [hj] with [hi,hr] using [subst_rowGram,subst_coisometry,subst_adjoint,subst_rightMap]
  exact (right_at _ _ _ _ _ _ hr hi hj).eqTrans
    (recode_eq _ (canonical_congr (adjoint_at _ _ _ _ _ hj hi) (point_canonical _)))

theorem fixed_adjoint (R L M : PTm n) (hr : Γ ⊢[PRAAx] coisometry R L M) :
    Γ ⊢[PRAAx] same (rightMap (gram R L M) (adjoint R L M) M M L) (adjoint R L M) M L :=
  chain (assoc (adjoint R L M) R (adjoint R L M) M L M L) (right_adjoint R L M hr)

theorem projection (R L M : PTm n) (hr : Γ ⊢[PRAAx] coisometry R L M) :
    Γ ⊢[PRAAx] orthogonal (gram R L M) M :=
  .andI (column_star R L M) (chain (flip (assoc (gram R L M) (adjoint R L M) R M M L M))
    (post R M (fixed_adjoint R L M hr)))

theorem intertwines (R U L M : PTm n)
    (hr : Γ ⊢[PRAAx] coisometry R L M) (hc : Γ ⊢[PRAAx] commutes U (gram R L M) M) :
    Γ ⊢[PRAAx] same (rightMap (induced R U L M) R L L M) (rightMap R U L M M) L M := by
  let B := adjoint R L M
  have v := chain (assoc U B R M M L M) (chain hc (assoc B R U M L M M))
  exact chain (assoc R (rightMap U B M M L) R L M L M) (chain (pre R L v)
    (left_product R B R U M L M M hr))

theorem unitary (R U L M : PTm n)
    (hr : Γ ⊢[PRAAx] coisometry R L M) (hc : Γ ⊢[PRAAx] commutes U (gram R L M) M)
    (hu : Γ ⊢[PRAAx] isometry U M) :
    Γ ⊢[PRAAx] isometry (induced R U L M) L := by
  let B := adjoint R L M
  let P := gram R L M
  let A := rightMap U B M M L
  have f : Γ ⊢[PRAAx] same (rightMap P A M M L) A M L :=
    chain (flip (assoc P U B M M M L)) (chain (post B L (flip hc))
      (chain (assoc U P B M M M L) (pre U M (fixed_adjoint R L M hr))))
  have e := expansion R (induced R U L M) A L M L (same_self (Γ := Γ) _ _ _)
  have g := chain e (pre (adjoint A M L) L f)
  have b := chain (flip (reverse_product (Γ := Γ) R B L M L)) (row_star R L M)
  exact identity_of_same (chain g (chain (moved_gram U A B M L hu (same_self _ _ _)) b)) hr

#print axioms projection
#print axioms intertwines
#print axioms unitary

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadInducedAction
