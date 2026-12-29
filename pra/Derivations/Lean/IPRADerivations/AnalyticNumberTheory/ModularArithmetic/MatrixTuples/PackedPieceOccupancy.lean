import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedPieceBit
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedTranslations
import IPRADerivations.Foundations.BoundedReflection

/-! # Finding a member of a finite shear piece

Search the whole space of scaled codes. A positive answer gives the
least member, and a negative answer makes every membership bit zero. -/

set_option autoImplicit false
set_option maxHeartbeats 1320000
set_option maxRecDepth 26000

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle

open_ipra exports
open LeanProofs.IPRA.Foundations.BoundedReflection (wit)

variable {n : ℕ} {Γ : List (Fm PTm n)} {F : PTm 2} {p a m d y z W T j : PTm n}

private def occupancyBody (F : PTm 2) : PTm 2 :=
  let l := fstT (var 1)
  let h := sndT (var 1)
  pieceBit F (fstT (fstT l)) (sndT (fstT l)) (fstT (sndT l)) (sndT (sndT l))
    (fstT (fstT h)) (sndT (fstT h)) (fstT (sndT h)) (sndT (sndT h)) (var 0)

def pieceOccupied (F : PTm 2) (p a m d y z W T : PTm n) :=
  exB (occupancyBody F) (size (pieceModulus p a) m m) (dims p a m d (pairT (pairT y z) (pairT W T)))

def pieceWitness (F : PTm 2) (p a m d y z W T : PTm n) :=
  wit (occupancyBody F) (size (pieceModulus p a) m m) (dims p a m d (pairT (pairT y z) (pairT W T)))

ipra_subst pieceOccupied [exB,allB,subst_size,subst_pieceModulus,subst_dims,subst_pairT,subst_ap2]
ipra_subst pieceWitness [wit,Search.mu,subst_size,subst_pieceModulus,subst_dims,subst_pairT,subst_ap2]

private theorem occupancyBody_at (F : PTm 2) (p a m d y z W T j : PTm n) :
    Γ ⊢[PRAAx] inst2 (occupancyBody F) j (dims p a m d (pairT (pairT y z) (pairT W T))) ≐
      pieceBit F p a m d y z W T j := by
  ipra_eval! [occupancyBody,dims,subst_pieceBit]

theorem pieceOccupied_cases (F : PTm 2) (p a m d y z W T : PTm n) :
    Γ ⊢[PRAAx] (pieceOccupied F p a m d y z W T ≐ zero) ⋎ (pieceOccupied F p a m d y z W T ≐ one) :=
  ex_cases _ _ _

theorem pieceOccupied_hit (h : Γ ⊢[PRAAx] pieceOccupied F p a m d y z W T ≐ one) :
    Γ ⊢[PRAAx] pieceClass F p a m d y z W T (pieceWitness F p a m d y z W T) := by
  let i := pieceWitness F p a m d y z W T
  have nz := (ex_elim _ h).andE₂
  have read := occupancyBody_at (Γ := Γ) F p a m d y z W T i
  refine (pieceBit_iff F p a m d y z W T i).iffMp ?_
  exact .orE (pieceBit_cases F p a m d y z W T i)
    (.botE _ (nz.wk.impE (read.wk.eqTrans .hyp0))) .hyp0

theorem pieceOccupied_miss (h : Γ ⊢[PRAAx] pieceOccupied F p a m d y z W T ≐ zero)
    (hj : Γ ⊢[PRAAx] lt j (size (pieceModulus p a) m m)) :
    Γ ⊢[PRAAx] pieceBit F p a m d y z W T j ≐ zero :=
  (occupancyBody_at F p a m d y z W T j).eqSymm.eqTrans (ex_none _ h hj)

#print axioms pieceOccupied_cases
#print axioms pieceOccupied_hit
#print axioms pieceOccupied_miss

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle
