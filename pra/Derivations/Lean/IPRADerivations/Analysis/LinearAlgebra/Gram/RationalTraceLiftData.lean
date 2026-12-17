import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalDualSide
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalAmbientLoss
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceScaleCap

/-! # Construct an integral cut and price it in the original field scale -/

set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 22000

namespace LeanProofs.IPRA.Analysis.PairedDiscriminants

open_ipra
open RationalBlockAlgebraDeterminant (isBlockAlgMat)
open RationalBlockMatrices (vcatMat hcatMat)
open RationalBlockTriangular (matAdd)
open RationalGramFactors (disc)
open RationalIntegralBlocks (integerRect)
open RationalLevelColumns (lifts)
open RationalMatrixAlgebra
open RationalProjectedLevel (constraints)
open RationalSelectedTests (forms)
open RationalSupMetric (denominatorOf)
open RationalSymmetricFactorization (symmetric positivePivots)

/-- Matrices before the two kernel splittings. The two blocks have m and k columns. -/
structure TraceLift (n : ℕ) where
  A : PTm n
  B : PTm n
  C : PTm n
  D : PTm n
  X : PTm n
  Z : PTm n
  L : PTm n
  F : PTm n
  R : PTm n
  W : PTm n
  G : PTm n
  Y : PTm n
  a : PTm n
  m : PTm n
  k : PTm n
  scale : PTm n
  weight : PTm n

namespace TraceLift

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {H N M f K : PTm n}

def kernel (l : TraceLift n) := hcatMat l.A l.B l.a l.m l.k

def image (l : TraceLift n) (b : PTm n) := hcatMat l.C l.D b l.m l.k

def integral (l : TraceLift n) (x : CutData n) : CutData n :=
  ⟨x.rank, x.term*l.scale, x.minor*l.scale, x.index, l.weight⟩

def side (l : TraceLift n) (x : CutData n) (s : TracePair n) (H U V M f j : PTm n) :=
  let h := two*f
  (l.integral x).computeSide H U V l.A l.C l.X l.Z l.L l.F l.R (s.tests h) l.W l.G l.Y
    l.a (s.v*h) l.m l.k M (two*h) j

def testRows (l : TraceLift n) (s : TracePair n) (H f K : PTm n) :=
  let h := two*f
  let b := s.v*h
  let e := two*h
  let d := l.m+l.k
  integerRect l.X l.m b ⋏ integerRect l.Z l.k b ⋏
    lifts l.A l.B l.C l.D l.F l.X l.Z l.a b l.m l.k b ⋏ integerRect l.R e d ⋏
    matEq (matMul (forms H (s.tests h) b e) (l.image b) e b d)
      (matAdd l.R (matMul K l.kernel e l.a d) e d) e d

def norm (l : TraceLift n) (x : CutData n) (s : TracePair n) (N f : PTm n) :=
  let h := two*f
  s.sizes h N x.term x.minor ⋏ le one x.minor ⋏ le one l.scale ⋏
    le (pw l.scale two) (pw (s.discriminant h) s.v)

theorem price (l : TraceLift n) (x : CutData n) (s : TracePair n) (U V j : PTm n)
    (reg : Γ ⊢[PRAAx] s.regular H (two*f)) (hm : Γ ⊢[PRAAx] le one M)
    (size : Γ ⊢[PRAAx] l.norm x s N f) (rows : Γ ⊢[PRAAx] l.testRows s H f K) :
    Γ ⊢[PRAAx] s.priced (l.side x s H U V M f j) H (two*f) N x.term x.minor := by
  dsimp only [testRows] at rows
  ipra_rcases rows as ⟨ix,iz,src,ir,eq⟩
  exact s.price_computeSide (l.integral x) U V l.L l.W l.G l.Y j reg size.andE₁
    size.andE₂.andE₁ (.eqRefl _) size.andE₂.andE₂.andE₂ ix iz hm src ir eq

#print axioms price

end TraceLift

end LeanProofs.IPRA.Analysis.PairedDiscriminants
