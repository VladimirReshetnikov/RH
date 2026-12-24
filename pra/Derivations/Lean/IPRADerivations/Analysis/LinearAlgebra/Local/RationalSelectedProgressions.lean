import IPRADerivations.Analysis.LinearAlgebra.Local.RationalSelectedCutoff

/-! # Interlaced counts of selected columns of positive bounded norm

For the same integral line, compare one sample from each of L blocks
of width q with another sample at a different offset. Neither the norm
threshold nor the number of blocks appears in the error. -/

set_option autoImplicit false
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open LeanProofs.IPRA.Foundations
open GeneratedModels (of_derivation)
open RationalIntegralBlocks (integerBasis integerRect)
open ModelCompleteness (pra_of_models)
open NaturalDistance (absd)
open RationalAffineDeterminant (retained_basis retained_rect)
open RowVariation (sampledSum)

def orbitSamples (E e d D C t P Q q r L : PTm 1) :=
  sampledSum (orbitOn E e d D C t P Q) q r L

theorem orbit_variation (E e d D C t P Q N : PTm 1) :
    ([] : List (Fm PTm 0)) ⊢[PRAAx] Fm.all (integerBasis E d ⟶ integerRect e d one ⟶
      integerRect P d one ⟶ integerRect Q d one ⟶ le one d ⟶
      le (RowVariation.V (orbitOn E e d D C t P Q) N (var 0)) (orbitCost d D C)) := by
  refine pra_of_models (.all (.imp (retained_basis _ _) (.imp (retained_rect _ _ _)
    (.imp (retained_rect _ _ _) (.imp (retained_rect _ _ _) (.qf ⟨trivial,trivial⟩)))))) fun M x => ?_
  have hx : Fin.cases x Fin.elim0 = ![x] := by funext i; fin_cases i; rfl
  rw [hx]
  intro base ie hp hq hd
  exact (orbit_variation_at (M := M) (x := x) (E := E) (e := e) (d := d)
    (P := P) (Q := Q) D C t N base ie hp hq hd).prefix (of_derivation .nil (le_refl _))

theorem orbit_progressions (E e d D C t P Q q r s L : PTm 1) :
    ([] : List (Fm PTm 0)) ⊢[PRAAx] Fm.all (integerBasis E d ⟶ integerRect e d one ⟶
      integerRect P d one ⟶ integerRect Q d one ⟶ le one d ⟶ le r q ⟶ le s q ⟶
      le (absd (orbitSamples E e d D C t P Q q r L) (orbitSamples E e d D C t P Q q s L))
        (orbitCost d D C)) := by
  refine pra_of_models (.all (.imp (retained_basis _ _) (.imp (retained_rect _ _ _)
    (.imp (retained_rect _ _ _) (.imp (retained_rect _ _ _) (.qf ⟨trivial,trivial,trivial,trivial⟩)))))) fun M x => ?_
  have hx : Fin.cases x Fin.elim0 = ![x] := by funext i; fin_cases i; rfl
  rw [hx]
  intro base ie hp hq hd hr hs
  have bound := orbit_variation_at (M := M) (x := x) (E := E) (e := e) (d := d)
    (P := P) (Q := Q) D C t (q*L) base ie hp hq hd
  exact bound.progressions (r := r) (s := s) (q := q) (L := L) hr hs (of_derivation .nil (le_refl _))

#print axioms orbit_variation
#print axioms orbit_progressions

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
