import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalGainScalarObservations

/-! Transfer the original signed scalar comparison to the common
gain mesh, preserving the negative sign on its left far term. -/

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalGainScalarMesh

open_ipra
open LeanProofs.IPRA.Analysis.Products (fact)
open LeanProofs.IPRA.AnalyticNumberTheory.Totient (phi)
open PrimeRemainderHarmonicBound (SmoothingData remainderPos remainderNeg)
open PrimeRemainderPairedSourceConfiguration (Inputs originalSource harmonicHorizon)
open PrimeRemainderPairedNearBound (selectedCutoff)
open SignedGammaWindowSelection.Grid (scalarAt)
open TerminalGainPrice (at_variable)
open TerminalGainScalarAmounts (amount)
open TerminalGainScalarObservations (combined gainAmount amount_at_integer)
open TerminalSmoothedMesh (withMesh)
open TerminalCenteredMesh (centreAt centre_at)

variable {Γ : List (Fm PTm 1)}

def ready (s : Inputs) (u c M L V : PTm 1) : Fm PTm 1 :=
  let N := selectedCutoff s u c
  let H := harmonicHorizon s
  let f := (originalSource s s.leftModulus).arithmetic.mesh
  let g := (originalSource s s.rightModulus).arithmetic.mesh
  le one f ⋏ le one g ⋏ le one M ⋏ le V f ⋏ le V g ⋏ le V M ⋏ le H L ⋏
    le (succ N*f*V) (fact H) ⋏ le (succ N*g*V) (fact H) ⋏ le (succ N*M*V) (fact L)

def errorBound (s : Inputs) (u c x L : PTm 1) :=
  let N := selectedCutoff s u c
  let q := phi s.leftModulus
  fact (harmonicHorizon s)*fact L*(x*fact x)*(N*fact N)*
    (u*(num 3+num 8*(succ x*q))+u*(num 3+num 8*(succ N*q))+
      c*q*(num 3+num 8*(succ N*phi s.rightModulus)))

private theorem reverse (a : SmoothingData) (M L V cp cn : PTm 1)
    (hN : Γ ⊢[PRAAx] le one a.cutoff)
    (ha : Γ ⊢[PRAAx] le one a.mesh) (hM : Γ ⊢[PRAAx] le one M)
    (va : Γ ⊢[PRAAx] le V a.mesh) (vM : Γ ⊢[PRAAx] le V M)
    (old : Γ ⊢[PRAAx] le (succ a.cutoff*a.mesh*V) (fact a.horizon))
    (later : Γ ⊢[PRAAx] le (succ a.cutoff*M*V) (fact L))
    (centre : Γ ⊢[PRAAx] le a.horizon L) :
    let y : PTm 1 := var 0
    let F := fact a.horizon
    let G := fact L
    let p := centreAt a.horizon L cp
    let n := centreAt a.horizon L cn
    let b := withMesh a M L
    Γ ⊢[PRAAx] le (V*F*remainderPos b y n+V*G*remainderNeg a y cp)
      (V*F*remainderNeg b y p+V*G*remainderPos a y cn+
        (F*G)*(a.cutoff*fact a.cutoff)*(num 3+num 8*(succ a.cutoff*phi a.modulus))) := by
  intro y F G p n b
  have reset : withMesh b a.mesh a.horizon = a := by cases a; rfl
  have cpEq := centre_at a.horizon L cp centre
  have cnEq := centre_at a.horizon L cn centre
  have transfer := TerminalCenteredMesh.signed (Γ := Γ) b a.mesh a.horizon y V p n cp cn
  simp only [y,at_variable,reset] at transfer
  have proof := transfer hN hM ha vM va later old cpEq.eqSymm cnEq.eqSymm
  refine le_congr (.eqRefl _) ?_ proof
  dsimp only [F,G,b,withMesh]
  ipra_ring

private theorem forward (a : SmoothingData) (M L V cp cn : PTm 1)
    (hN : Γ ⊢[PRAAx] le one a.cutoff)
    (ha : Γ ⊢[PRAAx] le one a.mesh) (hM : Γ ⊢[PRAAx] le one M)
    (va : Γ ⊢[PRAAx] le V a.mesh) (vM : Γ ⊢[PRAAx] le V M)
    (old : Γ ⊢[PRAAx] le (succ a.cutoff*a.mesh*V) (fact a.horizon))
    (later : Γ ⊢[PRAAx] le (succ a.cutoff*M*V) (fact L))
    (centre : Γ ⊢[PRAAx] le a.horizon L) :
    let y : PTm 1 := var 0
    let F := fact a.horizon
    let G := fact L
    let p := centreAt a.horizon L cp
    let n := centreAt a.horizon L cn
    let b := withMesh a M L
    Γ ⊢[PRAAx] le (V*G*remainderPos a y cn+V*F*remainderNeg b y p)
      (V*G*remainderNeg a y cp+V*F*remainderPos b y n+
        (F*G)*(a.cutoff*fact a.cutoff)*(num 3+num 8*(succ a.cutoff*phi a.modulus))) := by
  intro y F G p n b
  have cpEq := centre_at a.horizon L cp centre
  have cnEq := centre_at a.horizon L cn centre
  have transfer := TerminalCenteredMesh.signed (Γ := Γ) a M L y V cp cn p n
  simp only [y,at_variable] at transfer
  exact transfer hN ha hM va vM old later cpEq cnEq

private theorem collect (V F G H K u c q e d f
    np nn fp fn ap an np' nn' fp' fn' ap' an' : PTm 1)
    (near : Γ ⊢[PRAAx] le (V*G*np+V*F*nn') (V*G*nn+V*F*np'+F*G*H*e))
    (far : Γ ⊢[PRAAx] le (V*F*fp'+V*G*fn) (V*F*fn'+V*G*fp+F*G*K*d))
    (all : Γ ⊢[PRAAx] le (V*G*ap+V*F*an') (V*G*an+V*F*ap'+F*G*K*f)) :
    Γ ⊢[PRAAx] le (V*G*(u*K*np+H*(u*fn+c*q*ap))+V*F*(u*K*nn'+H*(u*fp'+c*q*an')))
      (V*G*(u*K*nn+H*(u*fp+c*q*an))+V*F*(u*K*np'+H*(u*fn'+c*q*ap'))+
        F*G*H*K*(u*e+u*d+c*q*f)) := by
  have together := add_le_add₂ (add_le_add₂ (mul_le_mul_left (u*K) near) (mul_le_mul_left (H*u) far))
    (mul_le_mul_left (H*(c*q)) all)
  exact le_congr (by ipra_ring) (by ipra_ring) together

private theorem flip_sums {a b c d e : PTm 1}
    (h : Γ ⊢[PRAAx] le (a+b) (c+d+e)) : Γ ⊢[PRAAx] le (b+a) (d+c+e) :=
  le_congr (add_comm a b) (congrAdd (add_comm c d) (.eqRefl e)) h

private theorem compare_rows (twist q q' x N mf mg h M L u c V cp cn gp gn : PTm 1)
    (hx : Γ ⊢[PRAAx] le one x) (hN : Γ ⊢[PRAAx] le x N)
    (hf : Γ ⊢[PRAAx] le one mf) (hg : Γ ⊢[PRAAx] le one mg) (hm : Γ ⊢[PRAAx] le one M)
    (vf : Γ ⊢[PRAAx] le V mf) (vg : Γ ⊢[PRAAx] le V mg) (vm : Γ ⊢[PRAAx] le V M)
    (level : Γ ⊢[PRAAx] le h L) (left : Γ ⊢[PRAAx] le (succ N*mf*V) (fact h))
    (right : Γ ⊢[PRAAx] le (succ N*mg*V) (fact h))
    (later : Γ ⊢[PRAAx] le (succ N*M*V) (fact L)) :
    let a : SmoothingData := ⟨twist,q,x,mf,h⟩
    let b : SmoothingData := ⟨twist,q,N,mf,h⟩
    let d : SmoothingData := ⟨twist,q',N,mg,h⟩
    let k := phi q
    let F := fact h
    let G := fact L
    let pc := centreAt h L cp
    let nc := centreAt h L cn
    let pg := centreAt h L gp
    let ng := centreAt h L gn
    let P := combined true a b d u c x N k cp cn gp gn
    let W := combined false a b d u c x N k cp cn gp gn
    let P' := combined true (withMesh a M L) (withMesh b M L) (withMesh d M L) u c x N k pc nc pg ng
    let W' := combined false (withMesh a M L) (withMesh b M L) (withMesh d M L) u c x N k pc nc pg ng
    let E := F*G*(x*fact x)*(N*fact N)*(u*(num 3+num 8*(succ x*k))+u*(num 3+num 8*(succ N*k))+
      c*k*(num 3+num 8*(succ N*phi q')))
    Γ ⊢[PRAAx] le (V*G*P+V*F*W') (V*G*W+V*F*P'+E) ⋏
    le (V*G*W+V*F*P') (V*G*P+V*F*W'+E) := by
  intro a b d k F G pc nc pg ng P W P' W' E
  have hN₁ := le_trans hx hN
  have nearOld := le_trans (mul_le_mul_right V (mul_le_mul_right mf (Common.succ_le_succ hN))) left
  have nearNew := le_trans (mul_le_mul_right V (mul_le_mul_right M (Common.succ_le_succ hN))) later
  have gather := collect (Γ := Γ) V F G (x*fact x) (N*fact N) u c k (num 3+num 8*(succ x*k)) (num 3+num 8*(succ N*k))
    (num 3+num 8*(succ N*phi q'))
  refine .andI ?_ ?_
  · have near := forward a M L V cp cn hx hf hm vf vm nearOld nearNew level
    have far := reverse b M L V cp cn hN₁ hf hm vf vm left later level
    have all := forward d M L V gp gn hN₁ hg hm vg vm right later level
    exact gather _ _ _ _ _ _ _ _ _ _ _ _ near far all
  · have near := reverse a M L V cp cn hx hf hm vf vm nearOld nearNew level
    have far := forward b M L V cp cn hN₁ hf hm vf vm left later level
    have all := reverse d M L V gp gn hN₁ hg hm vg vm right later level
    exact gather _ _ _ _ _ _ _ _ _ _ _ _ (flip_sums near) (flip_sums far) (flip_sums all)

/-- In either direction the same three observation errors suffice. -/
theorem compare_both (s : Inputs) (u c x M L V : PTm 1)
    (hx : Γ ⊢[PRAAx] le one x) (hN : Γ ⊢[PRAAx] le x (selectedCutoff s u c))
    (clocks : Γ ⊢[PRAAx] ready s u c M L V) :
    let F := fact (harmonicHorizon s)
    let G := fact L
    Γ ⊢[PRAAx] le (V*G*amount true s u c x+V*F*gainAmount false s u c x M L)
      (V*G*amount false s u c x+V*F*gainAmount true s u c x M L+errorBound s u c x L) ⋏
      le (V*G*amount false s u c x+V*F*gainAmount true s u c x M L)
        (V*G*amount true s u c x+V*F*gainAmount false s u c x M L+errorBound s u c x L) := by
  intro F G
  let y : PTm 1 := var 0
  let N := selectedCutoff s u c
  let f := originalSource s s.leftModulus
  let g := originalSource s s.rightModulus
  unfold ready at clocks
  ipra_rcases clocks as ⟨hf,hg,hm,vf,vg,vm,level,left,right,later⟩
  have together := compare_rows s.twist s.leftModulus s.rightModulus x N f.arithmetic.mesh g.arithmetic.mesh
    (harmonicHorizon s) M L u c V (scalarAt f.centerPos y) (scalarAt f.centerNeg y)
    (scalarAt g.centerPos y) (scalarAt g.centerNeg y) hx hN hf hg hm vf vg vm level left right later
  have positive := amount_at_integer (Γ := Γ) true s u c x
  have negative := amount_at_integer (Γ := Γ) false s u c x
  refine .andI ?_ ?_
  · exact le_congr (congrAdd (congrMul (.eqRefl (V*G)) positive.eqSymm) (.eqRefl _))
      (congrAdd (congrAdd (congrMul (.eqRefl (V*G)) negative.eqSymm) (.eqRefl _)) (.eqRefl _)) together.andE₁
  · exact le_congr (congrAdd (congrMul (.eqRefl (V*G)) negative.eqSymm) (.eqRefl _))
      (congrAdd (congrAdd (congrMul (.eqRefl (V*G)) positive.eqSymm) (.eqRefl _)) (.eqRefl _)) together.andE₂

/-- Compare the three original centered observations with the gain
mesh and pay each row in the direction used by the scalar inequality. -/
theorem compare (s : Inputs) (u c x M L V : PTm 1)
    (hx : Γ ⊢[PRAAx] le one x) (hN : Γ ⊢[PRAAx] le x (selectedCutoff s u c))
    (clocks : Γ ⊢[PRAAx] ready s u c M L V) :
    let F := fact (harmonicHorizon s)
    let G := fact L
    Γ ⊢[PRAAx] le (V*G*amount true s u c x+V*F*gainAmount false s u c x M L)
      (V*G*amount false s u c x+V*F*gainAmount true s u c x M L+errorBound s u c x L) :=
  (compare_both s u c x M L V hx hN clocks).andE₁

#print axioms compare_both
#print axioms compare

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalGainScalarMesh
