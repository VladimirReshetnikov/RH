import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborOrthogonalLines
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborLocalMembership
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborRowTests

/-! Zero-product tests on the actual local generators. The same
local criterion works on the forward column and on the transposed
inverse row. The latter reads the split coordinates of the cleared
row in the opposite order. -/

set_option autoImplicit false
set_option maxHeartbeats 165000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborGeneratorRows

open_ipra
open SpreadNeighborBasisChange (Basis)
open SpreadNeighborBasisProgram (source source_at)
open SpreadNeighborCodeExt (decoded)
open SpreadNeighborRankWeights.Program (localPrime localRank local_prime local_rank)
open SpreadNeighborLocalMembership (basis)
open SpreadNeighborOrthogonalLines (products subst_products sufficient)
open SpreadNeighborLineMembership (line places subst_line)
open SpreadNeighborIntegral (column subst_column)
open SpreadNeighborIntegralBasis (coordinate shape subst_shape)
open SpreadNeighborTraceInverse (matrix)
open SpreadNeighborLiftMatrix (lift subst_lift cleared subst_cleared)
open SpreadNeighborSplitInverse (right subst_right)
open SpreadNeighborRowTests (projection membership)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def atPlaces (H : Basis) (u w : PTm 2) (p i f z y : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift f) ⟶
    products H u w (Syn.shift p) (Syn.shift i)
      (pairT (var 0) (Syn.shift z)) (pairT (var 0) (Syn.shift y)))

def onColumns (H : Basis) (u w : PTm 2) (p i f N z y X : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift N) ⟶
    atPlaces H u w (Syn.shift p) (Syn.shift i) (Syn.shift f)
      (Syn.shift z) (column (Syn.shift X) (Syn.shift y) (var 0)))

ipra_subst atPlaces [Syn.subst_shift,Syn.shift_subst,subst_products]
ipra_subst onColumns [Syn.subst_shift,Syn.shift_subst,subst_atPlaces,subst_column]

theorem at_place (H : Basis) (S : PTm 1) (u w : PTm 2) (i x d y l : PTm n)
    (hp : Γ ⊢[PRAAx] Primes.prime (inst1 S (pairT i x))) :
    let p := inst1 S (pairT i x)
    let z := pairT l (pairT d (pairT (succ i) x))
    (Γ ⊢[PRAAx] products (basis H S) u w p i z y) →
    (Γ ⊢[PRAAx] line (basis H S) u w p i z y) := by
  intro p z h
  let P := localPrime S
  let K := source H.row P localRank
  let r := decoded (SpreadNeighborLocalUnit.row H.row P localRank)
  have a : Γ ⊢[PRAAx] inst1 P z ≐ p := local_prime S _ _ _ _
  have b : Γ ⊢[PRAAx] inst1 localRank z ≐ i := local_rank _ _ _ _
  have e := source_at H.row a b
  have hk : Γ ⊢[PRAAx] lt (inst1 K z) (succ i) :=
    lt_congr e.eqSymm (.eqRefl _) (SpreadNeighborLocalUnit.inside H.row p i z)
  have hu : Γ ⊢[PRAAx] gcd (inst2 r (inst1 K z) z) (p*p) ≐ one := by
    unfold K P
    ipra_rw [e] using [SpreadNeighborIdeal.subst_gcd]
    exact SpreadNeighborLocalUnit.unit H.row P localRank _ _ _ _ _ hp
      (local_prime S _ _ _ _) (local_rank _ _ _ _)
  exact sufficient (decoded H.mark) r u w hp a b hk hu h

theorem forward (H : Basis) (S : PTm 1) (u w : PTm 2) (i x d y f : PTm n)
    (hp : Γ ⊢[PRAAx] Primes.prime (inst1 S (pairT i x))) :
    let p := inst1 S (pairT i x)
    let z := pairT d (pairT (succ i) x)
    (Γ ⊢[PRAAx] atPlaces (basis H S) u w p i f z y) →
    (Γ ⊢[PRAAx] places (basis H S) u w p i f z y) := by
  intro p z h
  unfold z p
  ipra_enter [hl] with [hp] using [Fermat.subst_prime,subst_inst1,subst_line]
  have v := h.allOpen.wk.impE hl
  simp only [p,z,Syn.shift,subst_inst1,subst_pairT,PTm.subst_succ] at v
  exact at_place H S u w _ _ _ _ _ hp v

theorem inverse (H : Basis) (B U : SpreadNeighborIntegralBasis.Basis) (S F : PTm 1)
    (N i x d t G j : PTm n) (hp : Γ ⊢[PRAAx] Primes.prime (inst1 S (pairT i x)))
    (hj : Γ ⊢[PRAAx] lt j N) :
    let p := inst1 S (pairT i x)
    let z := pairT d (pairT (succ i) x)
    let y := pairT t (pairT (succ i) x)
    let f := inst1 F x
    let R := lift (matrix U F) N (p*p) y (cleared G N (p*p))
    (Γ ⊢[PRAAx] shape B N (p*p) y) →
    (Γ ⊢[PRAAx] right B U i f N (p*p) y) →
    (Γ ⊢[PRAAx] atPlaces (basis H S) (projection B U.second) (projection B U.first) p i f z
      (column G y j)) →
    (Γ ⊢[PRAAx] places (basis H S) (coordinate B B.first) (coordinate B B.second) p i f z
      (column R y j)) := by
  intro p z y f R hb g h
  have w := forward H S _ _ i x d (column G y j) f hp h
  dsimp only [R,p,z,y,f] at hb g ⊢
  ipra_enter [hl] with [hp,hj,hb,g] using [Fermat.subst_prime,subst_inst1,subst_shape,subst_right,
    subst_column,subst_lift,subst_cleared,subst_line]
  have v := w.allOpen
  simp only [f,y,Syn.shift,subst_column,subst_pairT,subst_inst1,PTm.subst_succ] at v
  exact membership (basis H S) B U F _ _ _ _ _ _ _ _ _ hp hj hl hb g (v.wk.impE hl)

#print axioms forward
#print axioms inverse

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborGeneratorRows
