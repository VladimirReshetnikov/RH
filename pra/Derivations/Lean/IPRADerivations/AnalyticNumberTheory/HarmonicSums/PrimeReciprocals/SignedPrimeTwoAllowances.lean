import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.SignedPrimeHeight

/-! # A finite prime bound from two separate allowances

Each row has its own multiplicity. Both the pointwise comparison
and its weighted sum allow signed entries in either row. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.SignedPrimeHeight

open_ipra
open GRH.SignedGammaWindowSelection.Grid (scalarAt)
open GRH.TerminalDeterminantProduct (primeMajorant weighted_column_le)
open GRH.TerminalGainCopies (copies copies_at repeated)
open GRH.TerminalGainPrice (at_variable)
open GRH.TerminalGainWeight (column)

variable {Γ : List (Fm PTm 1)}

def twoAllowances (X Y : ZB) (a b : PTm 1) := combine (copies X a) Y b

theorem two_allowances_at {n : ℕ} {Δ : List (Fm PTm n)}
    (X Y : ZB) (a b : PTm 1) (p x : PTm n) :
    Δ ⊢[PRAAx] ZT.eq ((twoAllowances X Y a b).val p x)
      (ZT.ofNat (scalarAt a x)*X.val p x+ZT.ofNat (scalarAt b x)*Y.val p x) := by
  apply ZT.derive
  rw [twoAllowances,ZT.toZ_eq (combine_at _ _ _ _ _),ZT.toZ_add,copies_at,ZT.toZ_add]

theorem total_two_allowances (s : Scale) (X Y : ZB) (a b : PTm 1) :
    Γ ⊢[PRAAx] ZT.eq (total s (twoAllowances X Y a b))
      (ZT.ofNat a*total s X+ZT.ofNat b*total s Y) := by
  have eq := repeated (Γ := Γ) X s.w a s.N (var 0)
  rw [at_variable] at eq
  apply ZT.derive
  rw [twoAllowances,ZT.toZ_eq (total_combine _ _ _ _),ZT.toZ_add,ZT.toZ_add]
  unfold total
  rw [ZT.toZ_eq eq]

theorem two_allowances (s : Scale) (A X Y : ZB) (a b γ Q : PTm 1) {M L : PTm 1}
    (hw : s.w = column M L)
    (hx : Γ ⊢[PRAAx] zle (ZT.ofNat s.U*total s X) (ZT.ofNat γ))
    (hy : Γ ⊢[PRAAx] zle (ZT.ofNat s.U*total s Y) (ZT.ofNat Q))
    (major : Γ ⊢[PRAAx] primeMajorant A (twoAllowances X Y a b) s.N) :
    Γ ⊢[PRAAx] zle (ZT.ofNat s.U*total s A) (ZT.ofNat (a*γ+b*Q)) := by
  have cmp : Γ ⊢[PRAAx] zle (total s A) (total s (twoAllowances X Y a b)) := by
    unfold total
    rw [hw]
    exact weighted_column_le _ _ _ _ _ major
  ipra_zle 𝔞 s.U*zsl cmp + 𝔞 a*zsl hx + 𝔞 b*zsl hy with
    -𝔞 s.U*ZT.toZ_eq (total_two_allowances s X Y a b)

#print axioms two_allowances_at
#print axioms total_two_allowances
#print axioms two_allowances

end LeanProofs.IPRA.AnalyticNumberTheory.SignedPrimeHeight
