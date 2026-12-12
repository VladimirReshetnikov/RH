import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalIndexAuxiliary

/-! Separate the twist comparison of the original Gram determinant
from the two block changes. The two selected determinants remain
distinct. The volume occurs once and only the paired gamma is raised
to the number of auxiliary columns. -/

set_option autoImplicit false
set_option maxHeartbeats 250000
set_option maxRecDepth 8000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalIndexSplit

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (sequence_length)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open GaussianPolynomialMonicCompanion (rowShape)
open RationalGaussianEmbedding (scalarOne)
open TerminalCorrectedGram (Data)
open TerminalCrossScalar (shaped)
open TerminalIndexedAction (action power)
open TerminalIndexedMatrix (same mul trans symm refl compose assoc)
open TerminalLocalRemainder (iterate)
open private shuffle from IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalIndexSplit

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem twist (F D G Z T m u : PTm n)
    (hm : Γ ⊢[PRAAx] le one m) (len : Γ ⊢[PRAAx] length F ≐ m)
    (hf : Γ ⊢[PRAAx] rowShape F m zero) (vol : Γ ⊢[PRAAx] paired F T D Z m) :
    Γ ⊢[PRAAx] paired F (TerminalCorrectedElement.element F D G Z m u)
      (iterate F G m scalarOne u) T m := by
  let P := iterate F G m scalarOne u
  unfold paired at vol ⊢
  have a := TerminalIndexedAction.product F D P m hm len hf
  have b := TerminalIndexedAction.product F (RationalMonicSplitProduct.productRemainder F D P m) Z m hm len hf
  have c := trans a (commute F D P m)
  have d := trans b (compose c (refl (action F Z m) m))
  have e := trans d (assoc (action F P m) (action F D m) (action F Z m) m)
  have t := compose (refl (Γ := Γ) (action F P m) m) (symm vol)
  have q := TerminalIndexedMatrix.trans e t
  unfold TerminalCorrectedElement.element
  exact q

private theorem collect (X Y A B U V W T H R m : PTm n)
    (e : Γ ⊢[PRAAx] same R (mul Y (mul X W m) m) m)
    (hx : Γ ⊢[PRAAx] same X (mul A U m) m)
    (hy : Γ ⊢[PRAAx] same Y (mul B V m) m)
    (comm : Γ ⊢[PRAAx] same (mul V A m) (mul A V m) m)
    (ht : Γ ⊢[PRAAx] same T (mul V U m) m)
    (hh : Γ ⊢[PRAAx] same H (mul T W m) m) :
    Γ ⊢[PRAAx] same R (mul B (mul A H m) m) m := by
  have a := trans (compose hy hx) (shuffle B V A U m comm)
  have b := trans a (compose (refl (mul B A m) m) (symm ht))
  have c := trans e (symm (assoc Y X W m))
  have d := trans c (compose b (refl W m))
  have g := trans d (assoc (mul B A m) T W m)
  have h := trans g (compose (refl (mul B A m) m) (symm hh))
  exact trans h (assoc B A H m)

theorem identity_of_blocks (a : Data n) (k L R A d B e X Y U V T : PTm n)
    (hm : Γ ⊢[PRAAx] le one a.degree)
    (vol : Γ ⊢[PRAAx] paired a.F T a.D a.Z a.degree)
    (gamma : Γ ⊢[PRAAx] paired a.F a.G U V a.degree)
    (left : Γ ⊢[PRAAx] paired a.F X (det a k A d)
      (iterate a.F U a.degree scalarOne (a.auxiliary k)) a.degree)
    (right : Γ ⊢[PRAAx] paired a.F Y (det a k B e)
      (iterate a.F V a.degree scalarOne (a.auxiliary k)) a.degree)
    (change : Γ ⊢[PRAAx] forward a.F X Y T (changed a L R).D a.degree) :
    Γ ⊢[PRAAx] identity a k L R A d B e := by
  have hh := twist a.F a.D a.G a.Z T a.degree (a.auxiliary k) hm
    (sequence_length _ _ _) (shaped _ _) vol
  have ht := auxiliary a.F a.G U V a.degree (a.auxiliary k) hm
    (sequence_length _ _ _) (shaped _ _) gamma
  let P := iterate a.F U a.degree scalarOne (a.auxiliary k)
  let Q := iterate a.F V a.degree scalarOne (a.auxiliary k)
  have h := trans ht (commute a.F P Q a.degree)
  unfold paired at left right hh
  unfold forward at change
  exact collect _ _ _ _ _ _ _ _ _ _ _ change left right (commute a.F Q (det a k A d) a.degree) h hh

#print axioms twist
#print axioms identity_of_blocks

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalIndexSplit
