import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborIntegralAtlas
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborFiniteChart
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborFiniteGroup
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborLiveBound

/-! Finite criteria for the marked neighbor atlas.

The class test is over explicitly bounded matrix pairs. The local
and global chart tests are over the finite record range, including
the noncanonical encodings that can have live projections. A passing
atlas supplies the integral and group hypotheses of the shell
estimate. The input tables, their coverage of actual square-shell
marks, and the lower count for those marks still have to be supplied. -/

set_option autoImplicit false
set_option maxHeartbeats 380000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborFiniteAtlas

open_ipra
open SpreadNeighborAtlas (Atlas live subst_live bound subst_bound width subst_width
  label subst_label owner subst_owner)
open SpreadNeighborIsometries (Matrices chart subst_chart)
open SpreadNeighborUniqueness (listed subst_listed)
open SpreadNeighborRepresentative (Family tag subst_tag row subst_row)
open SpreadNeighborLattice (preserves subst_preserves)
open SpreadNeighborIntegralAtlas (data)
open SpreadNeighborFiniteGroup (Frames checks subst_checks)
open SpreadNeighborBasisChange (negative)
open SpreadNeighborIntegralBasis (split)

variable {n : ℕ} {Γ : List (Fm PTm n)}

structure Tables where
  basis : SpreadNeighborIntegralBasis.Basis
  change : SpreadNeighborBasisChange.Basis
  atlas : Atlas
  matrices : Matrices
  size : PTm 1
  forms : PTm 2
  complement : PTm 2
  frames : Frames
  first : PTm 2
  second : PTm 2
  lifts : PTm 2
  parts : PTm 2

def family (B : Tables) : Family :=
  ⟨split B.basis (negative B.change) B.change.mark,
    B.matrices,B.atlas,B.size,B.forms,B.complement⟩

def record (B : Tables) (p i f J M N d x : PTm n) :=
  let U := B.matrices
  let A := B.atlas
  let y := pairT (inst2 B.complement d x) x
  lt (inst2 B.complement d x) J ⋏ (label A d x ≐ tag (family B) p i f d x) ⋏
    (width A d x ≐ inst2 A.source (label A d x) x) ⋏
    chart U A N d x ⋏ listed U A N d x ⋏
    preserves B.forms M N (pairT zero (pairT (owner d) x)) (pairT one y) (inst2 U.map d x) ⋏
    SpreadNeighborFiniteChart.chart B.basis B.change B.first B.second p i f N (pairT d x) y
      (inst2 U.map d x) (inst2 U.inverse d x) (inst2 B.lifts d x) (inst2 B.parts d x)

def finite (B : Tables) (p i f J L M N C x : PTm n) :=
  (inst1 B.size x ≐ N) ⋏ checks B.frames B.matrices B.atlas B.forms L M N C x ⋏
    Fm.all (lt (var 0) (bound B.atlas (Syn.shift x)) ⟶ live B.atlas (var 0) (Syn.shift x) ⟶
      record B (Syn.shift p) (Syn.shift i) (Syn.shift f) (Syn.shift J)
        (Syn.shift M) (Syn.shift N) (var 0) (Syn.shift x))

ipra_subst record [subst_label,subst_tag,subst_width,subst_chart,subst_listed,subst_preserves,
  subst_owner,SpreadNeighborFiniteChart.subst_chart]
ipra_subst finite [Syn.subst_shift,Syn.shift_subst,subst_inst1,subst_checks,subst_bound,subst_live,
  subst_record]

variable {B : Tables} {p i f J L M N C d x : PTm n}

theorem realized (hp : Γ ⊢[PRAAx] Primes.prime p)
    (h : Γ ⊢[PRAAx] record B p i f J M N d x) :
    Γ ⊢[PRAAx] row (family B) p i f J M N d x := by
  ipra_obtain ⟨a,b,c,u,v,w,g⟩ := h
  exact .andI a (.andI b (.andI c (.andI u (.andI v (SpreadNeighborFiniteChart.realized hp g w)))))

theorem sufficient (hp : Γ ⊢[PRAAx] Primes.prime p)
    (h : Γ ⊢[PRAAx] finite B p i f J L M N C x) :
    Γ ⊢[PRAAx] data (family B) p i f J M N x := by
  ipra_obtain ⟨size,groups,records⟩ := h
  refine .andI size (.andI (SpreadNeighborFiniteGroup.sufficient groups) ?_)
  ipra_enter [hd] with [hp] using [Fermat.subst_prime,subst_row,subst_live]
  have small := SpreadNeighborLiveBound.bounded B.atlas _ _ hd
  exact realized hp ((records.allOpen.wk.impE small).impE hd)

#print axioms sufficient

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborFiniteAtlas
