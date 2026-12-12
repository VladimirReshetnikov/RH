import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticePath
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeAction
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalCorrectedGram

/-! One local transition for D G^u Z splits into a volume transition,
u gamma transitions and a crossed Gram transition. Input, intermediate
and target bases may all vary with the prime. -/

set_option autoImplicit false
set_option maxHeartbeats 480000
set_option maxRecDepth 6500

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeCorrected

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry sequence_length)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open GaussianPolynomialMonicCompanion (rowShape)
open Primes (prime)
open RationalGaussianEmbedding (scalarOne)
open RationalMatrixProductDeterminant (product)
open RationalMonicScalarNorm (multiplicationMatrix)
open TerminalCorrectedElement (matrix shaped)
open TerminalIndexedAction (action)
open TerminalIndexedMatrix (lift same symm)
open TerminalInverseColumn (represented)
open TerminalLatticeMap (carries change_action then_map)
open TerminalLatticePath (steps walk)
open TerminalLocalRemainder (iterate)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def data (p F D G Z m u B L K T U V : PTm n) :=
  carries p (lift (multiplicationMatrix F Z m) m) B (entry K u) V m ⋏
  steps p (lift (multiplicationMatrix F G m) m) K U m u ⋏
  carries p (lift (multiplicationMatrix F D m) m) (entry K zero) L T m

def coordinates (m u T U V : PTm n) := product (product T (walk U m u) m) V m

theorem corrected (p F D G Z m u B L K T U V : PTm n)
    (hp : Γ ⊢[PRAAx] prime p)
    (hm : Γ ⊢[PRAAx] le one m) (len : Γ ⊢[PRAAx] length F ≐ m)
    (hf : Γ ⊢[PRAAx] rowShape F m zero) (hd : Γ ⊢[PRAAx] rowShape D m zero)
    (hg : Γ ⊢[PRAAx] rowShape G m zero) (hz : Γ ⊢[PRAAx] rowShape Z m zero)
    (maps : Γ ⊢[PRAAx] data p F D G Z m u B L K T U V) :
    Γ ⊢[PRAAx] carries p (lift (matrix F D G Z m u) m) B L (coordinates m u T U V) m := by
  have z := change_action (symm (represented F Z m hm hf hz)) maps.andE₁
  have d := change_action (symm (represented F D m hm hf hd)) maps.andE₂.andE₂
  have g := TerminalLatticePath.power p (multiplicationMatrix F G m) K U m u hp maps.andE₂.andE₁
  have law := TerminalLatticeAction.powered F G m u hm len hf hg
  unfold TerminalLatticeAction.law at law
  have aux := change_action law g
  have left := TerminalIndexedAction.product F D (iterate F G m scalarOne u) m hm len hf
  have both := change_action left (then_map hp aux d)
  have right := TerminalIndexedAction.product F
    (RationalMonicSplitProduct.productRemainder F D (iterate F G m scalarOne u) m) Z m hm len hf
  have all := change_action right (then_map hp z both)
  have actual := represented F (TerminalCorrectedElement.element F D G Z m u) m hm hf
    (shaped F D G Z m u)
  exact change_action actual all

theorem original (a : TerminalCorrectedGram.Data n) (p r B L K T U V : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hm : Γ ⊢[PRAAx] le one a.degree)
    (maps : Γ ⊢[PRAAx] data p a.F a.D a.G a.Z a.degree (a.auxiliary r) B L K T U V) :
    Γ ⊢[PRAAx] carries p (lift (a.A r) a.degree) B L
      (coordinates a.degree (a.auxiliary r) T U V) a.degree :=
  corrected p a.F a.D a.G a.Z a.degree (a.auxiliary r) B L K T U V hp hm
    (sequence_length _ _ _) (TerminalCrossScalar.shaped _ _)
    (TerminalCrossScalar.ready _ _ _ _ _ hm).andE₂.andE₂
    (TerminalCrossScalar.shaped _ _) (TerminalCrossScalar.shaped _ _) maps

#print axioms corrected
#print axioms original

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeCorrected
