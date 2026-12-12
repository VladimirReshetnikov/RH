import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborOrientedAtlas
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborDenominator

/-! Recover the weights of all repeated reverse labels from the
prices of the two adjacent ranks. The slot width for a marked
column uses its complement at orientation zero. Clamping it to
one makes the indicator total even before the chart tests pass. -/

set_option autoImplicit false
set_option maxHeartbeats 370000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborWeightedAtlas

open_ipra
open SpreadMassNeighbors (degree)
open SpreadNeighborAtlas (count common record)
open SpreadNeighborRelative (table)
open SpreadNeighborFiniteAtlas (Tables family)
open SpreadNeighborShellProgram (Parameters)
open SpreadNeighborAutomorphismList (order)
open SpreadNeighborSource (Source copy copy_at)
open SpreadNeighborRepresentative (indexed)
open SpreadNeighborAtlasBound (weights)
open SpreadNeighborOrientedAtlas (tables tests)
open SpreadNeighborDenominator (priced subst_priced at_class)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def width (C : PTm 2) (S : Source) : PTm 2 :=
  let x := sndT (var 1)
  let d := record (fstT (var 1)) (var 0) zero
  succ (pred (inst2 S.amount (inst2 C d x) (inst1 S.payload x)))

def allocate (B : Tables) (S : Source) : Tables :=
  {B with atlas := {B.atlas with weight := width B.complement S}}

def source (S : Source) := order S.parameters S.forms S.size

def prices (B : Tables) (P : Parameters) (S : Source) (J x : PTm n) :=
  priced (source S) S.amount J (common B.atlas x) (inst1 S.payload x) ⋏
    priced (order P B.forms B.size) B.atlas.ambient (count B.atlas x) (common B.atlas x) x

ipra_subst prices [subst_priced,SpreadNeighborAtlas.subst_common,SpreadNeighborAtlas.subst_count,
  subst_inst1]

variable {B : Tables} {P : Parameters} {S : Source} {p i f J L M N C D x K : PTm n}

theorem repeated (h : Γ ⊢[PRAAx] priced (source S) S.amount J K (inst1 S.payload x))
    (e : Γ ⊢[PRAAx] inst1 S.degree x ≐ D) (hd : Γ ⊢[PRAAx] le one D) :
    Γ ⊢[PRAAx] priced (copy S (source S)) (copy S S.amount) (J*D) K x := by
  ipra_enter [hj] with [h,e,hd] using [subst_priced]
  rw [copy_at,copy_at]
  unfold SpreadNeighborSource.original
  ipra_rw [e]
  exact at_class h (Division.quo_lt_of_lt_mul (Common.pos_of_one_le hd)
    (lt_congr (.eqRefl _) (mul_comm _ _) hj))

theorem positive (C : PTm 2) (S : Source) (t y : PTm n) :
    Γ ⊢[PRAAx] le one (inst2 (width C S) t y) := by
  change Γ ⊢[PRAAx] le one (Syn.subst ![t,y] (width C S))
  simp only [width,PTm.subst_succ]
  exact Common.one_le_succ _

theorem certified (a : Γ ⊢[PRAAx] prices B P S J x)
    (h : Γ ⊢[PRAAx] tests (allocate B S) P S p i f J L M N C x) :
    Γ ⊢[PRAAx] weights (indexed (family (tables (allocate B S) P S))) (J*degree p i f) x := by
  have b := a.andE₂
  refine .andI (repeated a.andE₁ h.andE₂.andE₂.andE₁ (SpreadMassNeighbors.positive p i f)) ?_
  ipra_enter [ht] with [b] using [subst_priced,SpreadNeighborAtlas.subst_count,SpreadNeighborAtlas.subst_common,
    SpreadNeighborAtlasBound.subst_positive]
  refine .andI (at_class b ht).andE₂ ?_
  ipra_enter [hi]
  exact positive B.complement S _ _

theorem sufficient (hp : Γ ⊢[PRAAx] Primes.prime p) (a : Γ ⊢[PRAAx] prices B P S J x)
    (h : Γ ⊢[PRAAx] tests (allocate B S) P S p i f J L M N C x) :
    let F := family (tables (allocate B S) P S)
    Γ ⊢[PRAAx] SpreadNeighborIntegralAtlas.data F p i f J M N x ⋏
      weights (indexed F) (J*degree p i f) x ⋏
      SpreadMassSquare.copies (table (indexed F)) S.amount J (degree p i f) x (inst1 S.payload x) := by
  intro F
  have w := certified a h
  exact .andI (SpreadNeighborOrientedAtlas.sufficient hp h w) (.andI w (SpreadNeighborOrientedAtlas.copies h))

#print axioms repeated
#print axioms sufficient

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborWeightedAtlas
