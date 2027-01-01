import IPRADerivations.Analysis.LinearAlgebra.Fillings.GaussianFillingAlignment
import IPRADerivations.Analysis.LinearAlgebra.Fillings.GaussianFillingProfileCases
import IPRADerivations.Combinatorics.OccupancyBlocks

/-! # Aligning diagrams after a common row increment

All positive-height columns still fit after the shift, since the new
profile fits. The equality of heights follows by transposition before
imposing the width limit. -/

set_option autoImplicit false
set_option maxHeartbeats 840000

namespace LeanProofs.IPRA.Analysis.GaussianFillingExtension

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalFillingProductAction (height)
open LeanProofs.IPRA.Combinatorics.Occupancy
  (prepend subst_prepend transpose_full transpose_shift transpose_lt three_prepend three_width)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.ThreeBlocks (body data subst_data)
open GaussianFillingBlocks (diagram subst_diagram block_height dimension_at)

variable {n : ℕ} {Γ : List (Fm PTm n)}
  {M W N L R T p k B x y : PTm n} {f g h : PTm 2}

theorem column_full (T : PTm n) (hp : Γ ⊢[PRAAx] lt p M) (hk : Γ ⊢[PRAAx] lt k W)
    (inc : Γ ⊢[PRAAx] prepend f g N L B (pairT p x) (pairT p y))
    (hb : Γ ⊢[PRAAx] lt k B) :
    Γ ⊢[PRAAx] height (entry (diagram g M W L T y) (p*W+k)) ≐ L :=
  (block_height g L T y hp hk).eqTrans (transpose_full inc hb)

theorem aligned_column (hp : Γ ⊢[PRAAx] lt p M) (hk : Γ ⊢[PRAAx] lt k W)
    (rank : Γ ⊢[PRAAx] le R T)
    (inc : Γ ⊢[PRAAx] prepend f g N L B (pairT p x) (pairT p y))
    (bound : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift L) ⟶
      le (inst2 g (var 0) (Syn.shift (pairT p y))) (Syn.shift W))) :
    Γ ⊢[PRAAx] alignedColumn (diagram f M W N R x) (diagram g M W L T y) W B p k := by
  have old := block_height f N R x hp hk
  have shift := transpose_shift k inc
  refine .andI (.impI ?_) (.impI ?_)
  · exact transpose_lt bound.wk (lt_congr (.eqRefl _) (old.eqTrans shift.eqSymm).wk .hyp0)
  · have room : lt (k+B) W :: Γ ⊢[PRAAx] lt (k+B) W := .hyp0
    have new := block_height g L T y hp.wk room
    exact .andI (old.wk.eqTrans (new.eqTrans shift.wk).eqSymm)
      (le_congr (dimension_at f N R x (Order.mul_add_lt_mul hp.wk hk.wk)).eqSymm
        (dimension_at g L T y (Order.mul_add_lt_mul hp.wk room)).eqSymm rank.wk)

theorem three_aligned (M a b : PTm n) (rank : Γ ⊢[PRAAx] le R T)
    (hf : Γ ⊢[PRAAx] prepend f f N L B x y)
    (hg : Γ ⊢[PRAAx] prepend g g N L B x y)
    (hh : Γ ⊢[PRAAx] prepend h h N L B x y)
    (bf : Γ ⊢[PRAAx] GaussianFillingBlocks.fits f L W y)
    (bg : Γ ⊢[PRAAx] GaussianFillingBlocks.fits g L W y)
    (bh : Γ ⊢[PRAAx] GaussianFillingBlocks.fits h L W y) :
    Γ ⊢[PRAAx] aligned (diagram (body f g h) M W N R (data a b x))
      (diagram (body f g h) M W L T (data a b y)) M W B := by
  unfold aligned alignedBlock
  ipra_enter [hp,hk] with [rank,hf,hg,hh,bf,bg,bh]
    using [subst_alignedColumn,subst_diagram,subst_data,subst_prepend,GaussianFillingBlocks.subst_fits]
  exact aligned_column hp hk rank (three_prepend _ _ _ hf hg hh)
    (three_width _ _ _ bf.andE₂ bg.andE₂ bh.andE₂)

#print axioms column_full
#print axioms aligned_column
#print axioms three_aligned

end LeanProofs.IPRA.Analysis.GaussianFillingExtension
