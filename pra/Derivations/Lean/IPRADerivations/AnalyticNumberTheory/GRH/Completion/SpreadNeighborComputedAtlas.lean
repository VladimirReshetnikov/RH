import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborSeparated

/-! Reduce the atlas check to the local maps, the trace frames and
separation of the ambient class representatives. Enumeration of the
marked columns and of the ambient automorphism groups is internal.
Only the complement orientations still need an injective list. -/

set_option autoImplicit false
set_option maxHeartbeats 350000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborComputedAtlas

open_ipra
open SpreadNeighborAtlas (live subst_live bound subst_bound label subst_label width subst_width
  owner subst_owner orientation subst_orientation)
open SpreadNeighborFiniteAtlas (Tables family)
open SpreadNeighborAutomorphismList (install)
open SpreadNeighborShellProgram (Parameters parameters subst_parameters)
open SpreadNeighborSeparated (separated subst_separated)
open SpreadNeighborRepresentative (tag subst_tag)
open SpreadNeighborIsometries (chart subst_chart)
open SpreadNeighborUniqueness (uniqueAt subst_uniqueAt)
open SpreadNeighborLattice (preserves subst_preserves)
open SpreadNeighborIntegralAtlas (data)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def record (B : Tables) (p i f J M N d x : PTm n) :=
  let U := B.matrices
  let A := B.atlas
  let y := pairT (inst2 B.complement d x) x
  let j := label A d x
  lt (inst2 B.complement d x) J ⋏ (j ≐ tag (family B) p i f d x) ⋏
    (width A d x ≐ inst2 A.source j x) ⋏ chart U A N d x ⋏
    uniqueAt U.oriented N N (inst2 A.sourceOrder j x) (pairT j x) (orientation d) ⋏
    preserves B.forms M N (pairT zero (pairT (owner d) x)) (pairT one y) (inst2 U.map d x) ⋏
    SpreadNeighborFiniteChart.chart B.basis B.change B.first B.second p i f N (pairT d x) y
      (inst2 U.map d x) (inst2 U.inverse d x) (inst2 B.lifts d x) (inst2 B.parts d x)

def tests (B : Tables) (P : Parameters) (p i f J L M N C x : PTm n) :=
  let A := install B P
  separated B P L M N C x ⋏
    Fm.all (lt (var 0) (bound A.atlas (Syn.shift x)) ⟶ live A.atlas (var 0) (Syn.shift x) ⟶
      record A (Syn.shift p) (Syn.shift i) (Syn.shift f) (Syn.shift J)
        (Syn.shift M) (Syn.shift N) (var 0) (Syn.shift x))

ipra_subst record [subst_label,subst_tag,subst_width,subst_chart,subst_uniqueAt,subst_orientation,
  subst_preserves,subst_owner,SpreadNeighborFiniteChart.subst_chart]
ipra_subst tests [Syn.subst_shift,Syn.shift_subst,subst_separated,subst_bound,subst_live,subst_record]

variable {B : Tables} {P : Parameters} {p i f J L M N C d x : PTm n}

theorem restore (a : Γ ⊢[PRAAx] parameters P B.size M N C x)
    (hd : Γ ⊢[PRAAx] live (install B P).atlas d x)
    (h : Γ ⊢[PRAAx] record (install B P) p i f J M N d x) :
    Γ ⊢[PRAAx] SpreadNeighborFiniteAtlas.record (install B P) p i f J M N d x := by
  ipra_obtain ⟨b,c,w,g,r,u⟩ := h
  have m := SpreadNeighborShellProgram.listed a hd.andE₂.andE₁
  exact .andI b (.andI c (.andI w (.andI g (.andI (.andI m r) u))))

theorem sufficient (hp : Γ ⊢[PRAAx] Primes.prime p)
    (h : Γ ⊢[PRAAx] tests B P p i f J L M N C x) :
    Γ ⊢[PRAAx] data (family (install B P)) p i f J M N x := by
  ipra_obtain ⟨g,records⟩ := h
  have a := g.andE₁
  apply SpreadNeighborFiniteAtlas.sufficient (L := L) (C := C) hp
  refine .andI a.andE₂.andE₁ (.andI (SpreadNeighborSeparated.sufficient g) ?_)
  ipra_enter [hb,hd] with [a] using [subst_parameters,subst_bound,subst_live,
    SpreadNeighborFiniteAtlas.subst_record]
  exact restore a hd ((records.allOpen.wk.wk.impE hb).impE hd)

#print axioms sufficient

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborComputedAtlas
