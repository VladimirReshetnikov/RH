import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalIndexCofactor

/-! Apply the cofactor criterion to the two actual reduced change
determinants. Each side may use a different exponent below the
effective index. The power basis uses coefficient integrality,
whereas a general basis uses stability under the two cofactors. -/

set_option autoImplicit false
set_option maxHeartbeats 155000
set_option maxRecDepth 6900

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalIndexSplit

open_ipra
open LeanProofs.IPRA.Analysis
open Primes (prime)
open RationalMonicScalarNorm (multiplicationMatrix)
open RationalMonicSplitProduct (productRemainder)
open RationalPrimeValuation (nonzero ratio)
open RationalScalarDeterminantGaussianEmbedding (determinant)
open SignedGammaWindowSelection.Grid (scalarAt)
open TerminalCorrectedGram (Data)
open TerminalCrossScalar (rows)
open TerminalIndexEffective (request)
open TerminalIndexedAction (action)
open TerminalIndexedMatrix (lift mul)
open TerminalLatticeMap (carries)
open TerminalLocalConstant (constant)
open TerminalOriginalPrimeExponent (SourceData)

variable {n : ℕ} {Γ : List (Fm PTm n)} (s : SourceData) (P τ h r u : PTm 1)

theorem tests_of_cofactors (G V : PTm 2) (a : Data n) (p x L R A d B e Z W l b : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hm : Γ ⊢[PRAAx] le one a.degree)
    (cols : Γ ⊢[PRAAx] TerminalWeightedPrice.pair p (scalar p (-s.rounded.val p x))
      (scalarAt r x) a.modulus a.degree L R a.rowCount a.columnCount a.entryDegree)
    (f : Γ ⊢[PRAAx] identity a (scalarAt r x) L R A d B e)
    (left : Γ ⊢[PRAAx] cofactor p a.modulus (det a (scalarAt r x) A d) Z a.degree l
      (request s one τ h p x))
    (right : Γ ⊢[PRAAx] cofactor p a.modulus (det a (scalarAt r x) B e) W a.degree b
      (request s one τ h p x)) :
    let i := ZT.ofNat (request s P τ h p x)
    let k := scalarAt r x
    Γ ⊢[PRAAx] tests s P τ h r u (ZB.ofNat G) (ZB.ofNat V)
      a p x L R (solve a k A d) (solve a k B e) i i := by
  intro i k
  let c := request s one τ h p x
  have t := unit_of_cofactor p a.modulus (det a k A d) Z a.degree l c hp hm cols.andE₁ left
  have v := unit_of_cofactor p a.modulus (det a k B e) W a.degree b c hp hm cols.andE₁ right
  exact tests_of_units s P τ h r u G V a p x L R A d B e (extension p a.modulus Z a.degree l c)
    (extension p a.modulus W a.degree b c) hp hm (.andI cols (.andI f (.andI t v)))

def stableCofactor (a : Data n) (p x D Z j B U : PTm n) :=
  le j (request s one τ h p x) ⋏
  productRemainder a.F D (rows Z a.degree) a.degree ≐ constant (ratio p j zero) a.degree ⋏
  carries p (lift (multiplicationMatrix a.F (rows Z a.degree) a.degree) a.degree) B B U a.degree

theorem images_of_stable (a : Data n) (p x L R C d J e Z H l b B T U W : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hm : Γ ⊢[PRAAx] le one a.degree)
    (hn : Γ ⊢[PRAAx] nonzero (determinant B a.degree))
    (f : Γ ⊢[PRAAx] identity a (scalarAt r x) L R C d J e)
    (y : Γ ⊢[PRAAx] carries p (mul (scaleMatrix (gainFactor s r p x) a.degree)
      (action a.F (changed a L R).D a.degree) a.degree) B B T a.degree)
    (left : Γ ⊢[PRAAx] stableCofactor s τ h a p x (det a (scalarAt r x) C d) Z l B U)
    (right : Γ ⊢[PRAAx] stableCofactor s τ h a p x (det a (scalarAt r x) J e) H b B W) :
    let c := request s one τ h p x
    Γ ⊢[PRAAx] images s τ h r a p x L R C d J e B T
      (dilate (slack p l c) U a.degree) (dilate (slack p b c) W a.degree) := by
  intro c
  have t := inside_of_cofactor p a.modulus (det a (scalarAt r x) C d) Z a.degree l c B U
    hp hm left.andE₁ left.andE₂.andE₁ left.andE₂.andE₂
  have v := inside_of_cofactor p a.modulus (det a (scalarAt r x) J e) H a.degree b c B W
    hp hm right.andE₁ right.andE₂.andE₁ right.andE₂.andE₂
  exact .andI hn (.andI f (.andI y (.andI t v)))

#print axioms tests_of_cofactors
#print axioms images_of_stable

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalIndexSplit
