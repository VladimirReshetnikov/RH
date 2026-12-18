import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalLiftPairingRank
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalLiftComparisonGram

/-! # An image comparison from local lift operators

Each operator gives the Gram form on its own starting space. The
nonsingularity test is made once, on the reference pairing, rather
than on the separate Gram matrices. -/

set_option autoImplicit false
set_option maxHeartbeats 1050000
set_option maxRecDepth 17500

namespace LeanProofs.IPRA.Analysis.RationalLiftCompression.Lift

open_ipra
open RationalChainVolume (relativeBody)
open RationalDivision (divide)
open RationalFullRankSolver (fullColumns)
open RationalLiftChainExchange (detBody)
open RationalLocalClearing (restrictionCost)
open RationalLocalInversion (scaleMat)
open RationalMatrixAlgebra (integralRect matEq matMul)
open RationalMatrixTraceAndProjectors (metricProjector)
open RationalPrimeValuation (nonzero value)
open RationalPulledMetric (rawGram raw_factor comparison)
open RationalScalarDeterminantGaussianEmbedding (determinant)
open RationalSymmetricFactorization (symmetric positivePivots)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def pairingTests (L : Lift n) (P : Partner n) (p S t t' : PTm n) (price : ZT n) :=
  let cost := restrictionCost p (metricProjector P.H P.V P.m L.k) P.F P.m P.m P.d
  symmetric L.H L.m ⋏ positivePivots L.H L.m ⋏ symmetric P.H P.m ⋏ positivePivots P.H P.m ⋏
  nonzero P.ρ ⋏ nonzero L.M ⋏
  matEq (pairing P.H P.V P.U P.m L.k)
    (scaleMat P.ρ (pairing L.H L.V L.U L.m L.k) L.k L.k) L.k L.k ⋏
  nonzero (determinant (pairing L.H L.V L.U L.m L.k) L.k) ⋏
  fullColumns P.F P.m P.d ⋏ integralRect p P.U P.m P.m ⋏
  matEq (matMul P.F P.X P.m P.d L.k) (matMul P.U P.V P.m P.m L.k) P.m L.k ⋏
  zle (ZT.ofNat S*(ZT.ofNat cost + value p t - value p t' -
    ZT.ofNat L.k*value p (divide L.M P.ρ))) price

theorem image_of_raw {L : Lift n} {P : Partner n} {p S i T T' x y : PTm n} {price : ZT n}
    {A R B A' R' B' : PTm 2} {d q d' q' : PTm 1}
    (nz : Γ ⊢[PRAAx] nonzero (inst2 (detBody B d) i x))
    (nz' : Γ ⊢[PRAAx] nonzero (inst2 (detBody B' d') i y))
    (h : Γ ⊢[PRAAx] rawGram A R B d q T L.H L.V L.m L.k i x)
    (h' : Γ ⊢[PRAAx] rawGram A' R' B' d' q' T' P.H P.V P.m L.k i y)
    (a : Γ ⊢[PRAAx] L.pairingTests P p S (inst2 (detBody B d) i x)
      (inst2 (detBody B' d') i y) price) :
    Γ ⊢[PRAAx] L.image P p S (inst2 (relativeBody (comparison A R B d q) B d) i x)
      (inst2 (relativeBody (comparison A' R' B' d' q') B' d') i y)
      (inst2 (detBody B d) i x) (inst2 (detBody B' d') i y) price := by
  dsimp only [pairingTests] at a
  ipra_rcases a as ⟨hs,hp,gs,gp,hr,hm,pair,ha,hf,hu,im,cost⟩
  have grams := paired_grams hs hp gs gp hr pair ha
  exact .andI grams.andE₁ (.andI grams.andE₂ (.andI hr (.andI hm
    (.andI (raw_factor nz h) (.andI (raw_factor nz' h')
      (.andI pair (.andI ha (.andI hf (.andI hu (.andI im cost))))))))))

#print axioms image_of_raw

end LeanProofs.IPRA.Analysis.RationalLiftCompression.Lift
