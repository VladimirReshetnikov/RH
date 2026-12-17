import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalFrameInteger
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalFrameField
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalLastBlock
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalLastMotion

/-! # The two determinant bounds from a graph of coordinates

Compute the product matrix from the image frame. Its scaled action
and last rows follow from the graph, and linearity from the original
coordinates. The integral frame certificate controls both determinants. -/

set_option autoImplicit false
set_option maxHeartbeats 1250000
set_option maxRecDepth 10500

namespace LeanProofs.IPRA.Analysis.PairedDiscriminants.TracePair

open_ipra
open LeanProofs.IPRA.DiophantineNumberTheory.Coprime (eq_of_dvd')
open RationalCoupled (scaled_rows)
open RationalBlockAlgebraDeterminant (isBlockHermitian isBlockAlgMat)
open RationalBlockMatrices (subst_hcatMat)
open RationalBlockTriangular (matAdd subst_matNeg)
open RationalDeterminantOrder (diagLe)
open RationalMatrixAlgebra
open RationalMetricGraph
open RationalPositiveDefiniteInverse (ratInv)
open RationalPrimeValuation (nonzero subst_nonzero)
open RationalScalarDeterminantGaussianEmbedding (determinant subst_determinant)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {H U N g h t d Y P B K f J i : PTm n}

theorem graph_product_sizes (s : TracePair n) {k c δ : PTm n} (x z : Coordinates n)
    (hh : Γ ⊢[PRAAx] le one h) (hk : Γ ⊢[PRAAx] le one k)
    (count : Γ ⊢[PRAAx] s.v ≐ g+one)
    (reg : Γ ⊢[PRAAx] s.regular H h)
    (herm : Γ ⊢[PRAAx] isBlockHermitian s.E s.a s.C s.v h s.G)
    (cap : Γ ⊢[PRAAx] diagLe (ratInv (s.trace h) h) (identityMat h) h)
    (nz : Γ ⊢[PRAAx] nonzero (determinant H (g*h+h)))
    (real : Γ ⊢[PRAAx] s.realColumns h f J i)
    (hc : Γ ⊢[PRAAx] isBlockAlgMat s.E s.a t d h x.constraint)
    (hneg : Γ ⊢[PRAAx] isBlockAlgMat s.E s.a one d h x.negPart)
    (hy : Γ ⊢[PRAAx] isBlockAlgMat s.E s.a d (t+one) h Y) :
    let p := g*h
    let r := t*h
    let m := d*h
    let b := p+h
    let M := x.products Y N h r m
    (Γ ⊢[PRAAx] s.integralProduct M P t h) →
    (Γ ⊢[PRAAx] k*c ≐ pw N h*frameTerm M P N t h) →
    (Γ ⊢[PRAAx] k*δ ≐ productMinor M t h) →
    (Γ ⊢[PRAAx] s.motion H h N U (inclusion p h) (inverseLast U p h) (reader p h)) →
    (Γ ⊢[PRAAx] z.frame Y p h r m) →
    (Γ ⊢[PRAAx] matEq (matMul U (x.exchangeWith z p h m) b b m)
      (matAdd (z.exchangeWith x p h m) (matMul K (x.system z r r m) b (r+r) m) b m) b m) →
    (Γ ⊢[PRAAx] le one δ ⋏ s.sizes h N c δ) := by
  intro p r m b M int size factor move image graph
  have dim : Γ ⊢[PRAAx] s.v*h ≐ g*h+h := by ipra_rw [count]; ipra_ring
  have alg := reg.andE₁.andE₁.andE₁
  have hl := reader_block alg (Prf.eqRefl (g*h)) count
  have hm := x.products_field N alg hc hneg hy
  have cols := x.frame_columns z N image graph
  dsimp only at cols
  have action := cols.andE₁
  have row := cols.andE₂
  ipra_rw [← dim] at nz using [subst_nonzero,subst_determinant]
  ipra_rw [← dim] at action using [subst_matEq,subst_matMul,subst_hcatMat,subst_matNeg]
  ipra_rw [← dim] at row using [subst_matEq,subst_matMul]
  exact s.of_product hh hk size factor reg herm cap move hl nz real int hm action row

theorem graph_sizes (s : TracePair n) (x z : Coordinates n)
    (hh : Γ ⊢[PRAAx] le one h) (hn : Γ ⊢[PRAAx] le one N)
    (count : Γ ⊢[PRAAx] s.v ≐ g+one)
    (reg : Γ ⊢[PRAAx] s.regular H h)
    (herm : Γ ⊢[PRAAx] isBlockHermitian s.E s.a s.C s.v h s.G)
    (cap : Γ ⊢[PRAAx] diagLe (ratInv (s.trace h) h) (identityMat h) h)
    (nz : Γ ⊢[PRAAx] nonzero (determinant H (g*h+h)))
    (real : Γ ⊢[PRAAx] s.realColumns h f J i)
    (hc : Γ ⊢[PRAAx] isBlockAlgMat s.E s.a t d h x.constraint)
    (hneg : Γ ⊢[PRAAx] isBlockAlgMat s.E s.a one d h x.negPart)
    (hy : Γ ⊢[PRAAx] isBlockAlgMat s.E s.a d (t+one) h Y) :
    let p := g*h
    let r := t*h
    let m := d*h
    let b := p+h
    let M := x.products Y N h r m
    (Γ ⊢[PRAAx] s.integralFrame M P B N t h) →
    (Γ ⊢[PRAAx] s.motion H h N U (inclusion p h) (inverseLast U p h) (reader p h)) →
    (Γ ⊢[PRAAx] z.frame Y p h r m) →
    (Γ ⊢[PRAAx] matEq (matMul U (x.exchangeWith z p h m) b b m)
      (matAdd (z.exchangeWith x p h m) (matMul K (x.system z r r m) b (r+r) m) b m) b m) →
    (Γ ⊢[PRAAx] le one (frameMinor M N t h) ⋏
      s.sizes h N (frameTerm M P N t h) (frameMinor M N t h)) := by
  intro p r m b M int move image graph
  dsimp only [integralFrame] at int
  ipra_rcases int as ⟨im,ip,ib,inv,ep,eq⟩
  have dim : Γ ⊢[PRAAx] (t+one)*h ≐ t*h+h := by ipra_ring
  have hk := pw_one_le hn h
  have factor := (eq_of_dvd' (Common.pos_of_one_le hk) (scaled_rows dim inv im ib eq)).eqSymm
  exact s.graph_product_sizes x z hh hk count reg herm cap nz real hc hneg hy
    (.andI im (.andI ip (.andI inv ep))) (.eqRefl _) factor move image graph

#print axioms graph_product_sizes
#print axioms graph_sizes

end LeanProofs.IPRA.Analysis.PairedDiscriminants.TracePair
