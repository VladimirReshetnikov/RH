import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadGramCompression

/-! A compressed table may use fewer rows. If R*R is the projector
onto the retained coordinates, then R and R*R give the same column
Gram matrix. No choice of complement is needed. -/

set_option autoImplicit false
set_option maxHeartbeats 320000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadMatrixCompression

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalMetric (qsub subst_qsub)
open GaussianRationalRightMapRank (rightMap)
open GaussianPositiveRealArithmetic (positive positive_congr)
open SpreadMatrixTrace (same chain pre post flip assoc star reverse_product)
open SpreadOrthogonalProjector (adjoint gram)
open SpreadProjectionPairing (orthogonal)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem expansion (R X A L M N : PTm n) (e : Γ ⊢[PRAAx] same X (rightMap R A L M N) L N) :
    Γ ⊢[PRAAx] same (gram X L N)
      (rightMap (adjoint A M N) (rightMap (gram R L M) A M M N) N M N) N N := by
  let B := adjoint A M N
  let C := adjoint R L M
  have left := chain (star e) (reverse_product R A L M N)
  have right := chain (pre C M e) (flip (assoc C R A M L M N))
  exact chain (post X N left) (chain (assoc B C X N M L N) (pre B N right))

theorem compressed (R X A L M N : PTm n) (hp : Γ ⊢[PRAAx] orthogonal (gram R L M) M)
    (e : Γ ⊢[PRAAx] same X (rightMap R A L M N) L N) :
    Γ ⊢[PRAAx] positive (qsub (energy (gram A M N) N N) (energy (gram X L N) N N)) := by
  let P := gram R L M
  let Y := rightMap P A M M N
  let B := adjoint A M N
  have left := chain (reverse_product P A M M N) (pre B N hp.andE₁)
  have h := energy_eq (chain (chain (post Y N left) (assoc B P Y N M M N))
    (chain (pre B N (chain (flip (assoc P P A M M M N)) (post A N hp.andE₂)))
      (flip (expansion R X A L M N e))))
  refine positive_congr ?_ (contracted P A M N hp)
  ipra_rw [h] using [subst_qsub]

#print axioms compressed

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadMatrixCompression
