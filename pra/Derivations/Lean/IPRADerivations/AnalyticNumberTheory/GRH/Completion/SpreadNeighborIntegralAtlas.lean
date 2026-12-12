import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborRepresentative

/-! The finite mass inequality from compatible integral charts.

The inputs still include complete tables of the ambient isometry
classes and their groups, the marked split charts, and the lower
bound for the weighted number of marks on the square shell. No
uniform pointwise density assertion for individual lattices is
needed. The upper bound uses the explicit reverse labels, lookup
of relative isometries and orientation multiplicities. -/

set_option autoImplicit false
set_option maxHeartbeats 530000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborIntegralAtlas

open_ipra
open LeanProofs.IPRA.Analysis.Products (fact)
open SpreadMassNeighbors (degree subst_degree)
open SpreadMassOrbit (mass)
open SpreadMassClocks (top bottom)
open SpreadNeighborAtlas (live label count common subst_live subst_label)
open SpreadNeighborRelative (table)
open SpreadNeighborCharts (ready)
open SpreadNeighborGroup (complete subst_complete)
open SpreadNeighborRepresentative (Family indexed row subst_row fits match_charts)
open SpreadNeighborAtlasBound (weights certified)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def data (B : Family) (p i f J M N x : PTm n) :=
  (inst1 B.size x ≐ N) ⋏ complete B.matrices B.atlas B.forms M N x ⋏
    Fm.all (live B.atlas (var 0) (Syn.shift x) ⟶ row B (Syn.shift p) (Syn.shift i) (Syn.shift f)
      (Syn.shift J) (Syn.shift M) (Syn.shift N) (var 0) (Syn.shift x))

ipra_subst data [Syn.subst_shift,Syn.shift_subst,subst_inst1,subst_complete,subst_live,subst_row]

variable {B : Family} {p i f J M N x d : PTm n}

theorem at_row (h : Γ ⊢[PRAAx] data B p i f J M N x) (hd : Γ ⊢[PRAAx] live B.atlas d x) :
    Γ ⊢[PRAAx] row B p i f J M N d x := by
  have a := h.andE₂.andE₂
  ipra_elim a at d with [hd] using [subst_live,subst_row]

theorem chart (hp : Γ ⊢[PRAAx] Primes.prime p) (h : Γ ⊢[PRAAx] data B p i f J M N x)
    (hd : Γ ⊢[PRAAx] live B.atlas d x) :
    Γ ⊢[PRAAx] SpreadNeighborMatched.row B.matrices (indexed B) N (J*degree p i f) d x := by
  have r := at_row h hd
  ipra_obtain ⟨_,_,w,c,l,_⟩ := r
  refine .andI (fits hp r) (.andI w (.andI c (.andI l ?_)))
  ipra_enter [he,j] with [hp,h,hd] using [Fermat.subst_prime,subst_data,subst_live,subst_label,
    SpreadNeighborMatched.subst_link]
  exact match_charts hp h.andE₁ h.andE₂.andE₁ hd he (at_row h hd) (at_row h he) j

theorem certify (hp : Γ ⊢[PRAAx] Primes.prime p) (h : Γ ⊢[PRAAx] data B p i f J M N x)
    (w : Γ ⊢[PRAAx] weights (indexed B) (J*degree p i f) x) :
    Γ ⊢[PRAAx] ready (table (indexed B)) B.atlas.weight (count B.atlas x)
      (J*degree p i f) (common B.atlas x) x := by
  refine certified _ _ _ w (SpreadNeighborMatched.oriented B.matrices _ N _ _ w ?_)
  ipra_enter [hd] with [hp,h] using [Fermat.subst_prime,subst_data,subst_live,subst_degree,
    SpreadNeighborMatched.subst_row]
  exact chart hp h hd

theorem estimate (base : PTm 2) (y D Z R L a : PTm n)
    (hp : Γ ⊢[PRAAx] Primes.prime p) (hi : Γ ⊢[PRAAx] le one i)
    (room : Γ ⊢[PRAAx] le (succ (num 4*f)) p) (hK : Γ ⊢[PRAAx] le one (common B.atlas x))
    (hf : Γ ⊢[PRAAx] le one f) (hd : Γ ⊢[PRAAx] le one D)
    (hz : Γ ⊢[PRAAx] le one Z) (half : Γ ⊢[PRAAx] le R (two*Z))
    (h : Γ ⊢[PRAAx] data B p i f J M N x)
    (w : Γ ⊢[PRAAx] weights (indexed B) (J*degree p i f) x)
    (copies : Γ ⊢[PRAAx] SpreadMassSquare.copies (table (indexed B)) base J (degree p i f) x y)
    (density : Γ ⊢[PRAAx] SpreadMassSquare.shell (table (indexed B)) (count B.atlas x) x p D f i Z R a) :
    Γ ⊢[PRAAx] SpreadMassStep.bound (num 4*mass base J y) (mass (table (indexed B)).ambient (count B.atlas x) x)
      (top D f L a) (bottom L a) (f*succ i) (pw (fact i) f) :=
  SpreadNeighborBound.estimate (table (indexed B)) B.atlas.weight base (count B.atlas x) J
    (common B.atlas x) x y p D f i Z R L a hp.andE₁ hi room hK hf hd hz half
    (certify hp h w) copies density

#print axioms certify
#print axioms estimate

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborIntegralAtlas
