import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadIndexLiteralBounds

/-! # Bound both families of supplemental columns at the same sample

Use the identity on the original table and the exchange of the two
polynomial blocks on the reflected table. Either table can have a
suffix after these blocks. -/

set_option autoImplicit false
set_option maxHeartbeats 1320000
set_option maxRecDepth 24000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeSample

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.RuntimePermutationWords (identity)
open LeanProofs.IPRA.Foundations.SequenceComposition
  (length stores extendByIdentity stores_self stores_append)
open GaussianRationalRankNullityCriterion (rank)
open GaussianRationalRowIndependence (transpose)
open Pairing (expanded dictionary)
open RationalAddressMap (identity_fixes)
open RationalArgmin (rationalLE)
open SourceCoefficientReductionCellDiagram (cellDiagram)
open SourceCoefficientReductionPivotMember (heightTotal)
open TerminalFillingProductAction (retainedFillingCount)
open TerminalGeneratorSide (reference)
open TerminalReferenceGram (count)
open TerminalRowGramMixedHadamard (auxiliaryColumns)
open TerminalSourceFamilyTable (familyAt tableSize columns)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {S q l L c G A B v m r U T d i M : PTm n}

theorem paired_supplements (F C u P X : PTm n)
    (hl : Γ ⊢[PRAAx] lt l (tableSize S)) (ht : Γ ⊢[PRAAx] le one (length (familyAt S q l)))
    (hi : Γ ⊢[PRAAx] lt i d) (hg : Γ ⊢[PRAAx] le one G)
    (e : Γ ⊢[PRAAx] r ≐ rank A v m)
    (pay : Γ ⊢[PRAAx] rationalLE (shortPrice S q l) M)
    (size : Γ ⊢[PRAAx] length U ≐ T) :
    let D := cellDiagram S q l
    let x := columns S
    let b := retainedFillingCount D x
    let k := count D x
    let w := SpreadColumnBasis.width D x*c
    let J := library L d (succ (pw q (heightTotal S l)))
    let V := expanded F C J d
    let Z := extendByIdentity (dictionary J) (length V) (succ T)
    let W := pool F d U u
    let Q := sourcePacket S q l L c G A B P v m
    let R := reflectedPackets (pairT T zero) Z Q c v k G X r
    let aux := fun H => auxiliaryColumns one
      (reference (TerminalReferenceGram.selected D x) (family W H c k v G X r) d i c b k v G X r)
      (b*c) v r zero M
    (Γ ⊢[PRAAx] stores U zero V) →
    (Γ ⊢[PRAAx] rank (transpose B v w) w v ≐ v) →
    (Γ ⊢[PRAAx] aux R ⋏ aux Q) := by
  intro D x b k w J V Z W Q R aux stored h
  have ok := identity_fixes ((pool_size F d U u).eqTrans size)
  have first : Γ ⊢[PRAAx] stores U zero J :=
    Foundations.SequenceComposition.stores_prefix stored (stores_append _ (stores_self _))
  have a := fixed_labels F u hi first ok
  have z := reflected_labels F C u hi stored size
  exact .andI (dictionary_columns X hl ht hg e pay z h
    (reflected_tail W (pairT T zero) Z Q c k v G X r))
    (dictionary_columns X hl ht hg e pay a h (fixed_tail Q c k v G r ok))

#print axioms paired_supplements

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeSample
