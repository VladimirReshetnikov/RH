import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedAmbientLinks
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedAmbientReturn
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedAmbientInverse
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedFixedEquivalence

/-! # A fixed-space equivalence from two copies of the level

One common action and one ambient test suffice. The two maps are
the actual composites CT and DS of an embedding and a retraction. -/

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 29800

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle

open_ipra


open Primes (prime)
open LeanProofs.IPRA.Analysis
open RationalMatrixAlgebra
open RationalMatrixFamilies (ambientPair compression_inverse)

variable {n : ℕ} {Γ : List (Fm PTm n)} {F A H : PTm 2}
  {p a m h z l d y w S C T D X Y s v W R j b V Z : PTm n}
open RationalMatrixFamilies (subst_ambientPair)

theorem ambientAction.fixedEquivalence (b : PTm n) {J : PTm n} (hp : Γ ⊢[PRAAx] prime p)
    (c : Γ ⊢[PRAAx] pieceClass F p a m s v z W R j)
    (u : Γ ⊢[PRAAx] ambientAction A H p a m h z l d y w S C T D)
    (g : Γ ⊢[PRAAx] levelSplittings H p a m h z l d w S C T D)
    (test : Γ ⊢[PRAAx] ambientPair d l S C T D J V V) :
    Γ ⊢[PRAAx] PackedRectangle.fixedEquivalence A p a m h z b V d y
      (matMul C T d l d) (matMul D S d l d) := by
  have units := linksLifts.units hp c (ambientAction.links b V u)
  refine .andI ?_ (.andI ?_ (.andI (ambientAction.test A p a m h z b y test) units))
  · unfold mapsFixed
    ipra_enter [f] with [hp,c,u,g,units] using [Fermat.subst_prime,subst_pieceClass,
      subst_ambientAction,subst_levelSplittings,subst_linksUnits,subst_fixedAtIdentity,
      subst_matMul,subst_matEq]
    exact .andI (linksUnits.carries hp c units f) (levelSplittings.recoverTarget hp c u g f)
  · unfold mapsFixed
    ipra_enter [f] with [hp,c,u,g] using [Fermat.subst_prime,subst_pieceClass,subst_ambientAction,
      subst_levelSplittings,subst_fixedAtIdentity,subst_matMul,subst_matEq]
    exact .andI (ambientAction.carriesBack hp c u f) (levelSplittings.recoverSource hp c u g f)

#print axioms ambientAction.fixedEquivalence

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle
