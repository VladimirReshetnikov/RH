import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullSeriesPathSource

/-! The product matrix of a supported linear cell consists entirely
of fixed, in-range columns of the original tables and padding by units. -/

set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 7300

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame

open_ipra
open LeanProofs.IPRA.Analysis
open RationalGaussianEmbedding (scalarOne)
open RationalGaussianEmbedding (scalarZero subst_scalarZero)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open TerminalModelGuard (theory maximal)
open TerminalContext (Uses close)
open TerminalRateAccount (prepend item)
open LeanProofs.ConciseIPRA
namespace FamilyNetwork
variable {M : PRAModel} {x : M.V} (a : FamilyNetwork 1)

theorem supported_atom_source (p D I : PTm 1) (W : PTm 2) (N : PTm 1) (A : PTm 2)
    (J : PTm 1) (B : PTm 2) (m R k r H s : PTm 1)
    (live : a.supportedCell (theory M x) (linearSamples p D I W N A J B m R k r H) s)
    (q : PTm 1) (hq : lt q (atomCount p J m (cellOrder p N J m R H s)) ∈ theory M x) :
    let i := cellOrder p N J m R H s
    let t := rem s (seriesStride p N J m R H)
    let f := atomRows (atomInputs p W N A J B m R k i t)
    atomSource (theory M x) W N A B m f q := by
  intro i t f
  let L := repeatedCount p J m
  let T := i * succ L
  have nil : Uses (theory M x) [] := by simp [Uses]
  obtain ⟨c,_,nz⟩ := live
  rw [linear_samples_at] at nz
  have split : lt q T ∈ theory M x ∨ le T q ∈ theory M x := close (maximal M x) nil (lt_or_le q T)
  rcases split with low | last
  case inr =>
    have use := prepend nz (prepend last (prepend hq nil))
    have hd := (series_cell_live p D I _ _ _ N R k r i t (item use 0)).andE₁
    refine Or.inr (Or.inl ⟨atomShift p N J m R i t,close (maximal M x) use hd,?_⟩)
    intro d
    unfold f
    rw [atom_rows_at,atom_inputs_at]
    exact close (maximal M x) use (atom_last_at _ _ _ _ _ _ _ _ _ _ _ _
      (le_antisymm (Common.le_of_lt_succ (item use 2)) (item use 1)))
  let j := quo q (succ L)
  let h := rem q (succ L)
  let b := spotSlot p N J m R i t j
  let y := spotChoice p N J m R i t j
  let w := chosenPath N L y
  let G := pw p (entry J b)
  let e := atomJump p N J m R k i t j
  have use := prepend nz (prepend low nil)
  have rect := rectangle_bounds i (succ L) q (item use 1)
  have bounds := atom_range p D I (inst2 W c (var 0)) N (inst2 A c (var 0)) J (inst2 B c (var 0))
    m R k r i t j h (item use 0) rect.andE₁
  refine jump_source W N A B m f q b (pathRadix N L) w G e L h ?_
    (close (maximal M x) use bounds.andE₁) (close (maximal M x) use bounds.andE₂.andE₁)
    (close (maximal M x) use rect.andE₂) ?_
  · intro d
    unfold f
    rw [atom_rows_at,atom_inputs_at]
    exact close (maximal M x) use (atom_before p _ N _ J _ m R k i t q (item use 1))
  · intro valid
    exact close (maximal M x) (prepend valid use) (bounds.andE₂.andE₂.wk.impE Prf.hyp0).andE₁

#print axioms supported_atom_source

end FamilyNetwork

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
