import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborLocalMap
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborDualChart
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborLattice

/-! Recover the integral chart conditions by testing two sets of
columns in each split factor. The columns of F are the images of
the integral basis. The auxiliary columns of R need only lift
the trace-dual rows modulo p². Both sets are reduced using the
same two local matrices. -/

set_option autoImplicit false
set_option maxHeartbeats 460000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborLocalChart

open_ipra
open SpreadNeighborCongruence (Split accepts subst_accepts)
open SpreadNeighborIntegral (lattice integral subst_integral column subst_column)
open SpreadNeighborLattice (preserves realizes)
open SpreadNeighborLocalMap (Maps compatible subst_compatible hits subst_hits)
open SpreadNeighborDualChart (evaluation subst_evaluation inverse_integral)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def places (D : Split) (S : Maps) (p i f x : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift f) ⟶
    compatible D S (Syn.shift p) (Syn.shift i) (pairT (var 0) (Syn.shift x)))

def image (D : Split) (S : Maps) (p i f x z : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift f) ⟶
    hits D S (Syn.shift p) (Syn.shift i) (pairT (var 0) (Syn.shift x)) (pairT (var 0) (Syn.shift z)))

def images (D : Split) (S : Maps) (p i f N x y F : PTm n) :=
  integral F N ⋏ Fm.all (lt (var 0) (Syn.shift N) ⟶
    image D S (Syn.shift p) (Syn.shift i) (Syn.shift f) (Syn.shift x)
      (column (Syn.shift F) (Syn.shift y) (var 0)))

def criterion (D : Split) (S : Maps) (p i f N x y F G R : PTm n) :=
  places D S p i f x ⋏ images D S p i f N x y F ⋏ images D S p i f N x y R ⋏
    Fm.all (integral (var 0) (Syn.shift N) ⟶ evaluation D (Syn.shift p) (Syn.shift i) (Syn.shift f)
      (Syn.shift N) (Syn.shift y) (Syn.shift G) (Syn.shift R) (var 0))

ipra_subst places [Syn.subst_shift,Syn.shift_subst,subst_compatible]
ipra_subst image [Syn.subst_shift,Syn.shift_subst,subst_hits]
ipra_subst images [Syn.subst_shift,Syn.shift_subst,subst_integral,subst_image,subst_column]
ipra_subst criterion [Syn.subst_shift,Syn.shift_subst,subst_places,subst_images,
  subst_integral,subst_evaluation]

variable {D : Split} {S : Maps} {p i f M N x y z F G R : PTm n}

theorem accepted (hp : Γ ⊢[PRAAx] Primes.prime p) (h : Γ ⊢[PRAAx] places D S p i f x)
    (g : Γ ⊢[PRAAx] image D S p i f x z) : Γ ⊢[PRAAx] accepts D p i f x z := by
  ipra_enter [hl] with [hp] using [Fermat.subst_prime,SpreadNeighborCongruence.subst_place]
  exact SpreadNeighborLocalMap.reverse hp (h.allOpen.wk.impE hl) (g.allOpen.wk.impE hl)

theorem included (hp : Γ ⊢[PRAAx] Primes.prime p) (h : Γ ⊢[PRAAx] places D S p i f x)
    (g : Γ ⊢[PRAAx] images D S p i f N x y F) : Γ ⊢[PRAAx] lattice D p i f N x y F := by
  refine .andI g.andE₁ ?_
  ipra_enter [hk] with [hp,h] using [Fermat.subst_prime,subst_places,subst_accepts,subst_column]
  exact accepted hp h (g.andE₂.allOpen.wk.impE hk)

theorem chart {T : PTm 2} {t : PTm n} (hp : Γ ⊢[PRAAx] Primes.prime p)
    (h : Γ ⊢[PRAAx] criterion D S p i f N x y F G R)
    (a : Γ ⊢[PRAAx] preserves T M N (pairT zero t) (pairT one y) F) :
    Γ ⊢[PRAAx] realizes D T p i f M N x y t F G := by
  ipra_obtain ⟨places,forward,lifts,dual⟩ := h
  exact .andI (included hp places forward)
    (.andI (inverse_integral (R := R) hp (.andI (included hp places lifts) dual)) a)

#print axioms chart

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborLocalChart
