import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborSource
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborComputedAtlas

/-! Both sets of automorphisms, and the marked vectors, now come
from finite enumeration. On each live chart it remains to check
the complement label and weight, the rational isometry and the
finite pairings for its integral images. -/

set_option autoImplicit false
set_option maxHeartbeats 360000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborOrientedAtlas

open_ipra
open SpreadMassNeighbors (degree subst_degree)
open SpreadNeighborAtlas (live subst_live bound subst_bound label subst_label width subst_width
  owner subst_owner orientation common subst_common)
open SpreadNeighborFiniteAtlas (Tables family)
open SpreadNeighborShellProgram (Parameters)
open SpreadNeighborSeparated (separated subst_separated)
open SpreadNeighborRepresentative (tag subst_tag below indexed)
open SpreadNeighborIsometries (chart subst_chart)
open SpreadNeighborUniqueness (orientation_lt)
open SpreadNeighborLattice (preserves subst_preserves)
open SpreadNeighborIntegralAtlas (data)
open SpreadNeighborSource (Source dimension subst_dimension unique copy_at)
open SpreadNeighborRelative (table)
open SpreadNeighborCharts (orders subst_orders source)
open SpreadNeighborAtlasBound (weights)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def tables (B : Tables) (P : Parameters) (S : Source) :=
  SpreadNeighborAutomorphismList.install (SpreadNeighborSource.install B S) P

def record (B : Tables) (p i f J M N d x : PTm n) :=
  let U := B.matrices
  let A := B.atlas
  let y := pairT (inst2 B.complement d x) x
  let j := label A d x
  lt (inst2 B.complement d x) J ⋏ (j ≐ tag (family B) p i f d x) ⋏
    (width A d x ≐ inst2 A.source j x) ⋏ chart U A N d x ⋏
    preserves B.forms M N (pairT zero (pairT (owner d) x)) (pairT one y) (inst2 U.map d x) ⋏
    SpreadNeighborFiniteChart.chart B.basis B.change B.first B.second p i f N (pairT d x) y
      (inst2 U.map d x) (inst2 U.inverse d x) (inst2 B.lifts d x) (inst2 B.parts d x)

def tests (B : Tables) (P : Parameters) (S : Source) (p i f J L M N C x : PTm n) :=
  let A := tables B P S
  separated B P L M N C x ⋏ le (dimension S x) N ⋏ (inst1 S.degree x ≐ degree p i f) ⋏
    Fm.all (lt (var 0) (bound A.atlas (Syn.shift x)) ⟶ live A.atlas (var 0) (Syn.shift x) ⟶
      record A (Syn.shift p) (Syn.shift i) (Syn.shift f) (Syn.shift J)
        (Syn.shift M) (Syn.shift N) (var 0) (Syn.shift x))

ipra_subst record [subst_label,subst_tag,subst_width,subst_chart,subst_preserves,subst_owner,
  SpreadNeighborFiniteChart.subst_chart]
ipra_subst tests [Syn.subst_shift,Syn.shift_subst,subst_separated,subst_dimension,subst_degree,
  subst_bound,subst_live,subst_record]

variable {B : Tables} {P : Parameters} {S : Source} {p i f J L M N C d x : PTm n}

theorem valid (hp : Γ ⊢[PRAAx] Primes.prime p)
    (h : Γ ⊢[PRAAx] record B p i f J M N d x) :
    Γ ⊢[PRAAx] lt (label B.atlas d x) (J*degree p i f) := by
  refine lt_congr h.andE₂.andE₁.eqSymm (.eqRefl _) ?_
  unfold tag
  have c : Γ ⊢[PRAAx] lt (inst2 (family B).complement d x) J := h.andE₁
  ipra_le 𝔞 (degree p i f)*sl c + sl (below (family B) p i f d x hp)

theorem restore (hp : Γ ⊢[PRAAx] Primes.prime p) (hN : Γ ⊢[PRAAx] inst1 B.size x ≐ N)
    (hs : Γ ⊢[PRAAx] le (dimension S x) N)
    (hw : Γ ⊢[PRAAx] orders (table (tables B P S).atlas) (J*degree p i f) (common B.atlas x) x)
    (hd : Γ ⊢[PRAAx] live (tables B P S).atlas d x)
    (h : Γ ⊢[PRAAx] record (tables B P S) p i f J M N d x) :
    Γ ⊢[PRAAx] SpreadNeighborComputedAtlas.record (tables B P S) p i f J M N d x := by
  have ord := (source _ _ _ _ _ hw (valid hp h)).andE₂
  have hr := orientation_lt _ _ _ _ hd h.andE₂.andE₂.andE₁ ord (.eqRefl _)
  ipra_obtain ⟨a,b,w,c,u⟩ := h
  exact .andI a (.andI b (.andI w (.andI c (.andI (unique hN hs hr) u))))

theorem sufficient (hp : Γ ⊢[PRAAx] Primes.prime p)
    (h : Γ ⊢[PRAAx] tests B P S p i f J L M N C x)
    (w : Γ ⊢[PRAAx] weights (indexed (family (tables B P S))) (J*degree p i f) x) :
    Γ ⊢[PRAAx] data (family (tables B P S)) p i f J M N x := by
  ipra_obtain ⟨g,hs,_,records⟩ := h
  have u : Γ ⊢[PRAAx] orders (table (tables B P S).atlas) (J*degree p i f) (common B.atlas x) x :=
    w.andE₁
  have hN := g.andE₁.andE₂.andE₁
  apply SpreadNeighborComputedAtlas.sufficient (B := SpreadNeighborSource.install B S) (P := P)
    (L := L) (C := C) hp
  refine .andI g ?_
  ipra_enter [hb,hd] with [hp,hN,hs,u] using [Fermat.subst_prime,subst_dimension,subst_orders,
    subst_degree,subst_common,subst_bound,subst_live,SpreadNeighborComputedAtlas.subst_record]
  exact restore hp hN hs u hd ((records.allOpen.wk.wk.impE hb).impE hd)

theorem copy_at_degree (S : Source) (j : PTm n) {D : PTm n}
    (h : Γ ⊢[PRAAx] inst1 S.degree x ≐ D) :
    Γ ⊢[PRAAx] inst2 (SpreadNeighborSource.copy S S.amount) j x ≐
      inst2 S.amount (quo j D) (inst1 S.payload x) := by
  rw [copy_at]
  exact congrInst2 S.amount (congrAp2 quoF (.eqRefl _) h) (.eqRefl _)

theorem copies (h : Γ ⊢[PRAAx] tests B P S p i f J L M N C x) :
    Γ ⊢[PRAAx] SpreadMassSquare.copies (table (indexed (family (tables B P S)))) S.amount J
      (degree p i f) x (inst1 S.payload x) := by
  have d := h.andE₂.andE₂.andE₁
  ipra_enter [hj] with [d] using [subst_degree]
  exact copy_at_degree S (var 0) d

#print axioms sufficient
#print axioms copies

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborOrientedAtlas
