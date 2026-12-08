import OMAStatements.S_oeis_a352801
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Sigma
import Mathlib.Data.Finset.Card
import Mathlib.Tactic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Data.Int.Basic
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fin.Basic
import Mathlib.Data.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Symmetric
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Matrix.Mul
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Data.Nat.Bitwise

section
/- Component RowPeel.lean -/
open Finset
open scoped BigOperators

namespace RowPeel

variable {α β : Type} [DecidableEq α] [DecidableEq β]

abbrev deg (s : Finset α) (e : α → β → Bool) (j : β) :=
  (s.filter (fun i => e i j)).card
abbrev row (t : Finset β) (e : α → β → Bool) (i : α) :=
  (t.filter (fun j => e i j)).card

def Free (e : α → β → Bool) : Prop :=
  ∀ i i' j j', i ≠ i' → j ≠ j' →
    ¬ (e i j = true ∧ e i j' = true ∧ e i' j = true ∧ e i' j' = true)

theorem sum_deg (s : Finset α) (t : Finset β) (e : α → β → Bool) :
    ∑ j ∈ t, deg s e j = ∑ i ∈ s, row t e i := by
  simp only [deg,row,Finset.card_eq_sum_ones,Finset.sum_filter]
  exact Finset.sum_comm

/-- Uniform pair bound for any row and any column subset, no use of Fin n enumeration. -/
theorem pairBudget (s : Finset α) (t : Finset β) (e : α → β → Bool) (h : Free e) :
    (∑ j ∈ t, (deg s e j * deg s e j - deg s e j))
      ≤ s.card * s.card - s.card := by
  let P := t.sigma (fun j => (s.filter (fun i => e i j)).offDiag)
  let f : (Σ _ : β, α × α) → α × α := fun x => x.2
  have fmem : Set.MapsTo f ↑P ↑s.offDiag := by
    intro x hx
    obtain ⟨a,b,c⟩ := Finset.mem_offDiag.mp ((Finset.mem_sigma.mp hx).2)
    exact Finset.mem_offDiag.mpr ⟨(Finset.mem_filter.mp a).1,(Finset.mem_filter.mp b).1,c⟩
  have hinj : Set.InjOn f ↑P := by
    rintro ⟨j,i,k⟩ hj ⟨l,i',k'⟩ hl he
    change (i,k) = (i',k') at he
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
    obtain ⟨a,b,c⟩ := Finset.mem_offDiag.mp ((Finset.mem_sigma.mp hj).2)
    obtain ⟨d,f,_⟩ := Finset.mem_offDiag.mp ((Finset.mem_sigma.mp hl).2)
    have eq : j=l := by
      by_contra hn
      exact h i k j l c hn ⟨(Finset.mem_filter.mp a).2,(Finset.mem_filter.mp d).2,
        (Finset.mem_filter.mp b).2,(Finset.mem_filter.mp f).2⟩
    subst l
    rfl
  have E := Finset.card_le_card_of_injOn f fmem hinj
  simpa [P,Finset.card_sigma,Finset.offDiag_card] using E

theorem pairBudgetInt (s : Finset α) (t : Finset β) (e : α → β → Bool) (h : Free e) :
  (∑ j ∈ t, (deg s e j:ℤ)*((deg s e j:ℤ)-1)) ≤ (s.card:ℤ)*((s.card:ℤ)-1) := by
  have cast (n : ℕ) : ((n*n-n:ℕ):ℤ) = (n:ℤ)*((n:ℤ)-1) := by
    have hn : n ≤ n*n := by cases n <;> simp [Nat.succ_mul]
    rw [Nat.cast_sub hn,Nat.cast_mul];ring
  have H : ((∑ j ∈ t, (deg s e j * deg s e j - deg s e j):ℕ):ℤ)
      ≤ ((s.card*s.card-s.card:ℕ):ℤ) := by exact_mod_cast pairBudget s t e h
  push_cast at H
  simpa only [cast] using H

theorem tangent (s : Finset α) (t : Finset β) (e : α → β → Bool)
    (h : Free e) (p : ℤ) :
    2*p*(∑ i ∈ s, (row t e i:ℤ)) ≤
      (s.card:ℤ)*((s.card:ℤ)-1)+(t.card:ℤ)*p*(p+1) := by
  have X : (∑ j ∈ t, (deg s e j:ℤ)) = ∑ i ∈ s, (row t e i:ℤ) := by
    exact_mod_cast sum_deg s t e
  have Y (j : β) : 2*p*(deg s e j:ℤ) ≤
          (deg s e j:ℤ)*((deg s e j:ℤ)-1)+p*(p+1) := by
    have L : 0 ≤ ((deg s e j:ℤ)-p)*((deg s e j:ℤ)-p-1) := by
      by_cases ha : 1 ≤ (deg s e j:ℤ)-p
      · exact mul_nonneg (by omega) (by omega)
      · exact mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
    nlinarith only [L]
  have Z := Finset.sum_le_sum (s:=t) (fun j _=>Y j)
  rw [←Finset.mul_sum,Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul,X] at Z
  have B := pairBudgetInt s t e h
  nlinarith only [Z,B]

/-- Pick at most k elements whose (natural) weights add to at least k. -/
theorem subweight (s : Finset α) (f : α→ℕ) (k : ℕ) (hk : k ≤ ∑ i ∈ s, f i) :
    ∃ z ⊆ s, z.card ≤ k ∧ k ≤ ∑ i ∈ z, f i := by
  induction s using Finset.induction_on generalizing k with
  | empty =>
    simp only [Finset.sum_empty] at hk
    have : k=0 := by omega
    subst k
    exact ⟨∅,by simp⟩
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi] at hk
    by_cases h : f i=0
    · obtain ⟨z,zs,zc,zw⟩ := ih k (by omega)
      exact ⟨z,fun j hj => Finset.mem_insert_of_mem (zs hj),zc,zw⟩
    by_cases h' : k≤f i
    · by_cases k0:k=0
      · exact ⟨∅,by simp [k0]⟩
      · exact ⟨{i},by simp,by simp;omega,by simpa using h'⟩
    · obtain ⟨z,zs,zc,zw⟩ := ih (k-f i) (by omega)
      have ni : i∉z := fun q=>hi (zs q)
      refine ⟨insert i z,Finset.insert_subset_iff.mpr ⟨Finset.mem_insert_self _ _,?_⟩,?_,?_⟩
      · exact fun j hj=>Finset.mem_insert_of_mem (zs hj)
      · rw [Finset.card_insert_of_notMem ni];omega
      · rw [Finset.sum_insert ni];omega

theorem pad (s z : Finset α) (hz : z⊆s) (k : ℕ)
    (low : z.card≤k) (hi : k ≤ s.card) :
    ∃ w, z⊆w ∧ w⊆s ∧ w.card=k := by
  have cap : k-z.card ≤ (s\z).card := by rw [Finset.card_sdiff_of_subset hz];omega
  obtain ⟨v,vsub,vcard⟩ := Finset.exists_subset_card_eq cap
  have D : Disjoint z v := Finset.disjoint_left.mpr (fun j hj hv => (Finset.mem_sdiff.mp (vsub hv)).2 hj)
  refine ⟨z∪v,Finset.subset_union_left,Finset.union_subset hz ?_,?_⟩
  · exact fun j hj=>(Finset.mem_sdiff.mp (vsub hj)).1
  · rw [Finset.card_union_of_disjoint D,vcard];omega

/-- An abstract peeling step. The row degrees never change when other rows are removed:
the hard input is that every block of exactly m rows cannot average q+1. -/
theorem deficit_le (s : Finset α) (d : α→ℕ) (q m k : ℕ)
    (hm : m ≤ s.card) (hk : k ≤ s.card-m) (hk0 : 0<k)
    (block : ∀ t⊆s, t.card=m → (∑ i ∈ t, d i) < (q+1)*m)
    (full : q*s.card+m-k ≤ ∑ i ∈ s, d i)
    (smallm : k ≤ m) :
    (∑ i ∈ s, (q-d i)) < k := by
  classical
  let low := s.filter (fun i => d i≤q)
  let high := s.filter (fun i => q<d i)
  have hh : high.card < m := by
    by_contra! hh
    obtain ⟨v,vh,vc⟩ := Finset.exists_subset_card_eq hh
    have vs : v⊆s := fun i hi => (Finset.mem_filter.mp (vh hi)).1
    have vn := block v vs vc
    have vv : ∑ _i ∈ v, (q+1) ≤ ∑ i ∈ v, d i := Finset.sum_le_sum (fun i hi => (Finset.mem_filter.mp (vh hi)).2)
    have vv' : (q+1)*m ≤ ∑ i ∈ v, d i := by
      simpa only [Finset.sum_const,nsmul_eq_mul,vc,Nat.mul_comm m (q+1),Nat.cast_id] using vv
    exact (not_le_of_gt vn) vv' 
  have ds : low.card+high.card=s.card := by
    have hds : Disjoint low high := by
      apply Finset.disjoint_left.mpr;intro i hi hj;exact (Nat.not_lt_of_ge (Finset.mem_filter.mp hi).2) (Finset.mem_filter.mp hj).2
    have E : low∪high=s := by
      ext i
      constructor
      · intro H
        rcases Finset.mem_union.mp H with H|H
        · exact (Finset.mem_filter.mp H).1
        · exact (Finset.mem_filter.mp H).1
      · intro H
        by_cases h : d i≤q
        · exact Finset.mem_union.mpr (Or.inl (Finset.mem_filter.mpr ⟨H,h⟩))
        · exact Finset.mem_union.mpr (Or.inr (Finset.mem_filter.mpr ⟨H,by omega⟩))
    rw [←Finset.card_union_of_disjoint hds,E]
  have B := Nat.le_add_of_sub_le (show s.card-m ≤ low.card by omega)
  by_contra! ha
  have L : (∑ i ∈ low, (q-d i)) = ∑ i ∈ s, (q-d i) := by
    unfold low
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro i _
    split <;> omega
  obtain ⟨z,zs,zc,zw⟩ := subweight low (fun i=>q-d i) k (by rw [L];exact ha)
  obtain ⟨w,zwsub,ws,wc⟩ := pad low z zs (s.card-m) (by omega) (by omega)
  have cont : w⊆s := fun i hi => (Finset.mem_filter.mp (ws hi)).1
  let t := s\w
  have tc : t.card=m := by dsimp [t];rw [Finset.card_sdiff_of_subset cont,wc];omega
  have tsub : t⊆s := Finset.sdiff_subset
  have bound := block t tsub tc
  have mass : k≤∑ i∈w, (q-d i) := le_trans zw (Finset.sum_le_sum_of_subset_of_nonneg zwsub (fun _ _ _=>Nat.zero_le _))
  have pair : (∑ i∈w, d i)+(∑ i∈w, (q-d i))=q*(s.card-m) := by
    rw [←Finset.sum_add_distrib]
    calc
      _ = ∑ _i∈w, q := by
           apply Finset.sum_congr rfl; intro i hi
           have h := (Finset.mem_filter.mp (ws hi)).2
           omega
      _ = _ := by simp [nsmul_eq_mul,wc,Nat.mul_comm]
  have E : (∑ i ∈ t, d i)+(∑ i ∈ w, d i)=∑ i ∈ s, d i := by
    dsimp [t]; exact Finset.sum_sdiff cont
  rw [Nat.add_mul,Nat.one_mul] at bound
  have R : q*s.card=q*m+q*(s.card-m) := by
    rw [←Nat.mul_add,Nat.add_sub_of_le hm]
  omega

end RowPeel


end

section
/- Component Degree125.lean -/
namespace Degree125

def N : ℤ := 15744
def T : ℤ := 1982883
def H0 : ℤ := 14883
def D0 : ℤ := 861
def P : ℤ := 119
def choose2x (x : ℤ) := x*(x-1)
def twiceF (m : ℤ) := 2*P*126*m - N*P*(P+1) - choose2x m

theorem constants : 125*N+H0=T ∧ H0+D0=N ∧ 126*N-T=D0 := by
  norm_num [N,T,H0,D0]

theorem peel_scalar :
  twiceF (H0+9)>0 ∧ 9 ≤ N-(H0+9) ∧
  125*N+(H0+9)-1-9 < T := by
  norm_num [N,T,H0,P,twiceF,choose2x]

theorem degreeCap (d a : ℤ) (a8 : a ≤ 8) (loc : 124*d-a ≤ N-1) : d ≤ 127 := by
  unfold N at loc
  omega

theorem excessNeeds (a g e : ℤ) (ha : a ≤ 8) (he : e ≤ a)
    (hg : 0 ≤ g) (loc : 124*127+g-e ≤ N-1) :
    5 ≤ e ∧ g ≤ 3 ∧ 124 ≤ 127-g := by
  unfold N at loc
  omega

theorem excessCap (a U low n₁ : ℤ) (ha : 0 ≤ a) (ha8 : a ≤ 8)
    (weighted : 5*U ≤ 124*a) (lowEq : low=D0+U-a)
    (upper : n₁ ≤ low) (tenUnion : 10 ≤ U → 10*124-45 ≤ n₁) :
    U ≤ 9 := by
  unfold D0 at lowEq
  by_contra! h
  have E := tenUnion (by omega)
  omega

def H (a u : ℤ) := H0+a-u
def lower2 (a u : ℤ) := 10*(D0+u)-12*a+twiceF (H a u)+2*P*u
def upper2 (a u : ℤ) := 2*(125*(D0+u)-2*a-7*H a u-125*u)

theorem gapPolynomial (a u : ℤ) :
    lower2 a u - upper2 a u = a*(229-a)+u*(2*a+11-u) := by
  unfold lower2 upper2 H H0 D0 twiceF choose2x N P
  ring

theorem regularity (a u L : ℤ) (ha0 : 0 ≤ a) (ha8 : a ≤ 8)
    (hu0 : 0 ≤ u) (hu9 : u ≤ 9) (low : lower2 a u ≤ 2*L)
    (high : 2*L ≤ upper2 a u) :
    a=0 ∧ u=0 ∧ L=4*D0 := by
  have hgap : a*(229-a)+u*(2*a+11-u) ≤ 0 := by
    rw [← gapPolynomial]
    omega
  have na : 0 ≤ a*(229-a) := mul_nonneg ha0 (by omega)
  have nu : 0 ≤ u*(2*a+11-u) := mul_nonneg hu0 (by omega)
  have e : a=0 := by
    by_contra h
    have Q : 0<a*(229-a) := mul_pos (by omega) (by omega)
    omega
  have f : u=0 := by
    by_contra h
    have Q : 0<u*(2*a+11-u) := mul_pos (by omega) (by omega)
    omega
  subst a u
  norm_num [lower2,upper2,H,H0,D0,twiceF,choose2x,N,P] at low high ⊢
  omega

def D1 : ℤ := 860
def H1 : ℤ := 14884
def F1 (m : ℤ) := 2*P*126*m - N*P*(P+1) - choose2x m

theorem unrestricted_peel :
  125*N+H1=T+1 ∧ F1 (H1+15)>0 ∧
  15 ≤ N-(H1+15) ∧ 125*N+(H1+15)-1-15<T+1 := by
  norm_num [N,T,H1,P,F1,choose2x]

theorem unrestricted_excess_cap (a b U V la lb union_u union_v : ℤ)
    (ha0 : 0 ≤ a) (ha : a ≤ 14) (hb0 : 0 ≤ b) (hb : b ≤ 14)
    (hu : 5*U ≤ 124*b) (hv : 5*V ≤ 124*a)
    (hla : la=D1+U-a) (hlb : lb=D1+V-b)
    (lu : union_u ≤ lb) (lv : union_v ≤ la)
    (u15 : 15 ≤ U → 15*118-105 ≤ union_u)
    (v15 : 15 ≤ V → 15*118-105 ≤ union_v)
    (u10 : 10 ≤ U → 10*118-45 ≤ union_u)
    (v10 : 10 ≤ V → 10*118-45 ≤ union_v) :
    U ≤ 9 ∧ V ≤ 9 := by
  unfold D1 at hla hlb
  have hU14 : U ≤ 14 := by by_contra! h; have e:=u15 h;omega
  have hV14 : V ≤ 14 := by by_contra! h; have e:=v15 h;omega
  constructor
  · by_contra! h; have e:=u10 h;omega
  · by_contra! h; have e:=v10 h;omega

def upper2Un (a b U V : ℤ) := 2*(125*(D1+V)-2*b-7*(H1+a-U)-125*U)
def lower2Un (a b U V : ℤ) := 10*(D1+V)-12*b+F1 (H1+a-U)+2*P*U

theorem unrestricted_gap (a b U V : ℤ) :
    lower2Un a b U V - upper2Un a b U V =
      476-8*b+a*(235-a)+U*(253+2*a-U)-240*V := by
  unfold lower2Un upper2Un H1 D1 F1 choose2x N P
  ring

theorem unrestricted_contradiction (a b U V L : ℤ)
    (ha0 : 0 ≤ a) (ha14 : a ≤ 14) (hb14 : b ≤ 14)
    (hu0 : 0 ≤ U) (hu9 : U ≤ 9) (hUV : V ≤ U)
    (lo : lower2Un a b U V ≤ 2*L)
    (hi : 2*L ≤ upper2Un a b U V) : False := by
  have A : 0 ≤ a*(235-a) := mul_nonneg ha0 (by omega)
  have C : 0 ≤ U*(13+2*a-U) := mul_nonneg hu0 (by omega)
  have gap : 0 < lower2Un a b U V - upper2Un a b U V := by
    rw [unrestricted_gap]
    linarith only [A,C,hb14,hUV]
  omega

end Degree125


end

section
/- Component Local125.lean -/
open Finset
open scoped BigOperators
namespace Local125
open RowPeel
variable {α β : Type} [DecidableEq α] [DecidableEq β]

def nbs (t : Finset β) (e : α→β→Bool) (i : α) := t.filter (fun j => e i j)

theorem stepNat (s : Finset α) (t : Finset β) (e : α→β→Bool)
    (h : Free e) (i : α) (hi : i ∈ s) :
    (∑ j ∈ nbs t e i, (deg s e j - 1)) ≤ s.card-1 := by
  let js := nbs t e i
  let Q := js.sigma (fun j => (s.filter (fun k => e k j)).erase i)
  let f : (Σ _ : β, α) → α := fun x => x.2
  have hd (j : β) (hj : j ∈ js) : i ∈ s.filter (fun k => e k j) :=
    Finset.mem_filter.mpr ⟨hi,(Finset.mem_filter.mp hj).2⟩
  have hfm : Set.MapsTo f ↑Q ↑(s.erase i) := by
    intro x hx
    obtain ⟨a,b⟩ := Finset.mem_erase.mp (Finset.mem_sigma.mp hx).2
    exact Finset.mem_erase.mpr ⟨a,(Finset.mem_filter.mp b).1⟩
  have hfi : Set.InjOn f ↑Q := by
    rintro ⟨j,k⟩ hj ⟨l,k'⟩ hl he
    change k=k' at he
    subst k'
    obtain ⟨ni,ep⟩ := Finset.mem_erase.mp (Finset.mem_sigma.mp hj).2
    obtain ⟨_,eq⟩ := Finset.mem_erase.mp (Finset.mem_sigma.mp hl).2
    have H : j=l := by
      by_contra hn
      exact h k i j l ni hn ⟨(Finset.mem_filter.mp ep).2,(Finset.mem_filter.mp eq).2,
         (Finset.mem_filter.mp (Finset.mem_sigma.mp hj).1).2,
         (Finset.mem_filter.mp (Finset.mem_sigma.mp hl).1).2⟩
    subst l
    rfl
  have M := Finset.card_le_card_of_injOn f hfm hfi
  rw [Finset.card_erase_of_mem hi,show Q.card=∑ j ∈ js, ((s.filter (fun k => e k j)).erase i).card by simp [Q,Finset.card_sigma]] at M
  refine le_trans (le_of_eq ?_) M
  apply Finset.sum_congr rfl
  intro j hj
  rw [Finset.card_erase_of_mem (hd j hj)]

theorem stepInt (s : Finset α) (t : Finset β) (e : α→β→Bool)
    (h : Free e) (i : α) (hi : i ∈ s) :
    (∑ j ∈ nbs t e i, ((deg s e j:ℤ)-1)) ≤ (s.card:ℤ)-1 := by
  have is : 1 ≤ s.card := Finset.card_pos.mpr ⟨i,hi⟩
  have H : ((∑ j ∈ nbs t e i, (deg s e j-1):ℕ):ℤ) ≤ ((s.card-1:ℕ):ℤ) := by
    exact_mod_cast stepNat s t e h i hi
  rw [Nat.cast_sub is] at H
  push_cast at H
  refine le_trans (le_of_eq ?_) H
  apply Finset.sum_congr rfl
  intro j hj
  have allOnesZ : i ∈ s.filter (fun k => e k j) := Finset.mem_filter.mpr ⟨hi,(Finset.mem_filter.mp hj).2⟩
  rw [Nat.cast_sub (Finset.card_pos.mpr ⟨i,allOnesZ⟩)]
  simp

def loss (s : Finset α) (e : α→β→Bool) (j : β) := 125-deg s e j
def locLoss (s : Finset α) (t : Finset β) (e : α→β→Bool) (i : α) :=
  ∑ j ∈ nbs t e i, loss s e j
def highs (s : Finset α) (t : Finset β) (e : α→β→Bool) (i : α) :=
  ((nbs t e i).filter (fun j=>126≤deg s e j)).card

theorem local_estimate (s : Finset α) (t : Finset β) (e : α→β→Bool)
    (h : Free e) (i : α) (hi : i ∈ s) :
    124*(row t e i:ℤ)+(highs s t e i:ℤ)-(locLoss s t e i:ℤ) ≤ (s.card:ℤ)-1 := by
  let V := nbs t e i
  have P (j : β) :
      (124+(if 126≤deg s e j then 1 else 0)-(loss s e j:ℤ)) ≤ (deg s e j:ℤ)-1 := by
    by_cases H : deg s e j≤125
    · rw [if_neg (by omega)] 
      unfold loss
      rw [Nat.cast_sub H]
      omega
    · rw [if_pos (by omega)]
      unfold loss
      rw [Nat.sub_eq_zero_of_le (by omega)]
      simp
      omega
  have M := Finset.sum_le_sum (s:=V) (fun j _=>P j)
  rw [Finset.sum_sub_distrib,Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul] at M
  have condsum : (∑ j ∈ V, (if 126≤deg s e j then (1:ℤ) else 0)) = (highs s t e i:ℤ) := by
    unfold highs
    rw [Finset.card_eq_sum_ones]; push_cast; rw [Finset.sum_filter]
  rw [condsum] at M
  have E : (∑ j ∈ V,(loss s e j:ℤ)) = (locLoss s t e i:ℤ) := by
    unfold locLoss
    simp [V]
  rw [E] at M
  have H := stepInt s t e h i hi
  change (∑ j ∈ V,_)≤_ at H
  simpa [V,nbs,mul_comm] using le_trans M H

theorem localLoss_le (s : Finset α) (t : Finset β) (e : α→β→Bool) (i : α) :
    locLoss s t e i ≤ ∑ j ∈ t, loss s e j := by
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _=>Nat.zero_le _)

theorem local_cap125 (s : Finset α) (t : Finset β) (e : α→β→Bool)
    (h : Free e) (hs : s.card=15744)
    (Q : (∑ j ∈ t, loss s e j) ≤ 14) (i : α) (hi : i ∈ s) :
    row t e i ≤ 127 := by
  have H := local_estimate s t e h i hi
  have L := localLoss_le s t e i
  rw [hs] at H
  omega

theorem excess_local125 (s : Finset α) (t : Finset β) (e : α→β→Bool)
    (h : Free e) (hs : s.card=15744) (i : α) (hi : i ∈ s)
    (hu : row t e i=127) :
    5+highs s t e i ≤ locLoss s t e i := by
  have H := local_estimate s t e h i hi
  rw [hs,hu] at H
  omega

def excess (s : Finset α) (t : Finset β) (e : α→β→Bool) :=
  s.filter (fun i=>row t e i=127)

theorem weighted_cap (s : Finset α) (t : Finset β) (e : α→β→Bool)
    (h : Free e) (hs : s.card=15744) :
    5*(excess s t e).card ≤ 124*(∑ j ∈ t, loss s e j) := by
  let X := excess s t e
  have low : ∑ _i ∈ X, (5:ℕ) ≤ ∑ i ∈ X, locLoss s t e i := by
    apply Finset.sum_le_sum;intro i hi
    have hi' := Finset.mem_filter.mp hi
    have E := excess_local125 s t e h hs i hi'.1 hi'.2
    omega
  have flipSum : (∑ i ∈ X, locLoss s t e i) = ∑ j ∈ t, deg X e j * loss s e j := by
    unfold locLoss nbs
    dsimp only [deg]
    simp only [Finset.sum_filter,Finset.card_eq_sum_ones,Finset.sum_mul,mul_one,one_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    by_cases eq : loss s e j=0
    · simp [eq]
    · apply Finset.sum_congr rfl
      intro i _
      by_cases q : e i j <;> simp [q]
  have per (j : β) : deg X e j * loss s e j ≤ 124 * loss s e j := by
    by_cases eq : loss s e j=0
    · simp [eq]
    · have cap : deg X e j ≤ deg s e j := Finset.card_le_card
        (fun i hi => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp hi).1).1,
            (Finset.mem_filter.mp hi).2⟩)
      have d : deg s e j ≤ 124 := by unfold loss at eq;omega
      exact Nat.mul_le_mul_right _ (le_trans cap d)
  have up := Finset.sum_le_sum (s:=t) (fun j _=>per j)
  rw [←Finset.mul_sum] at up
  rw [flipSum] at low
  have ans := le_trans low up
  simpa [Nat.mul_comm, X] using ans

end Local125


end

section
/- Component Local27.lean -/
open Finset
open scoped BigOperators
namespace Local27
open RowPeel
variable {α β : Type} [DecidableEq α] [DecidableEq β]
abbrev nbs (t : Finset β) (e : α→β→Bool) (i : α) := Local125.nbs t e i

def loss (s : Finset α) (e : α→β→Bool) (j : β) := 27-deg s e j
def locLoss (s : Finset α) (t : Finset β) (e : α→β→Bool) (i : α) :=
  ∑ j ∈ nbs t e i, loss s e j
def highs (s : Finset α) (t : Finset β) (e : α→β→Bool) (i : α) :=
  ((nbs t e i).filter (fun j=>28≤deg s e j)).card

theorem local_estimate (s : Finset α) (t : Finset β) (e : α→β→Bool)
    (h : Free e) (i : α) (hi : i ∈ s) :
    26*(row t e i:ℤ)+(highs s t e i:ℤ)-(locLoss s t e i:ℤ) ≤ (s.card:ℤ)-1 := by
  let V := nbs t e i
  have P (j : β) :
      (26+(if 28≤deg s e j then 1 else 0)-(loss s e j:ℤ)) ≤ (deg s e j:ℤ)-1 := by
    by_cases H : deg s e j≤27
    · rw [if_neg (by omega)] 
      unfold loss
      rw [Nat.cast_sub H]
      omega
    · rw [if_pos (by omega)]
      unfold loss
      rw [Nat.sub_eq_zero_of_le (by omega)]
      simp
      omega
  have M := Finset.sum_le_sum (s:=V) (fun j _=>P j)
  rw [Finset.sum_sub_distrib,Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul] at M
  have condsum : (∑ j ∈ V, (if 28≤deg s e j then (1:ℤ) else 0)) = (highs s t e i:ℤ) := by
    unfold highs
    rw [Finset.card_eq_sum_ones]; push_cast; rw [Finset.sum_filter]
  rw [condsum] at M
  have E : (∑ j ∈ V,(loss s e j:ℤ)) = (locLoss s t e i:ℤ) := by
    unfold locLoss
    simp [V]
  rw [E] at M
  have H := Local125.stepInt s t e h i hi
  change (∑ j ∈ V,_)≤_ at H
  simpa [V,nbs,Local125.nbs,RowPeel.row,mul_comm] using le_trans M H

theorem localLoss_le (s : Finset α) (t : Finset β) (e : α→β→Bool) (i : α) :
    locLoss s t e i ≤ ∑ j ∈ t, loss s e j := by
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _=>Nat.zero_le _)

theorem local_cap27 (s : Finset α) (t : Finset β) (e : α→β→Bool)
    (h : Free e) (hs : s.card=750)
    (Q : (∑ j ∈ t, loss s e j) ≤ 17) (i : α) (hi : i ∈ s) :
    row t e i ≤ 29 := by
  have H := local_estimate s t e h i hi
  have L := localLoss_le s t e i
  rw [hs] at H
  omega

theorem excess_local27 (s : Finset α) (t : Finset β) (e : α→β→Bool)
    (h : Free e) (hs : s.card=750) (i : α) (hi : i ∈ s)
    (hu : row t e i=29) :
    5+highs s t e i ≤ locLoss s t e i := by
  have H := local_estimate s t e h i hi
  rw [hs,hu] at H
  omega

def excess (s : Finset α) (t : Finset β) (e : α→β→Bool) :=
  s.filter (fun i=>row t e i=29)

theorem subsetLoss (s X : Finset α) (t : Finset β) (e : α→β→Bool)
    (hX : X⊆s) :
    (∑ i ∈ X, locLoss s t e i) ≤ 26*(∑ j ∈ t, loss s e j) := by
  have flipSum : (∑ i ∈ X, locLoss s t e i) = ∑ j ∈ t, deg X e j * loss s e j := by
    unfold locLoss nbs Local125.nbs
    dsimp only [deg]
    simp only [Finset.sum_filter,Finset.card_eq_sum_ones,Finset.sum_mul,mul_one,one_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    by_cases eq : loss s e j=0
    · simp [eq]
    · apply Finset.sum_congr rfl
      intro i _
      by_cases q : e i j <;> simp [q]
  have per (j : β) : deg X e j * loss s e j ≤ 26 * loss s e j := by
    by_cases eq : loss s e j=0
    · simp [eq]
    · have cap : deg X e j ≤ deg s e j := Finset.card_le_card
        (fun i hi => Finset.mem_filter.mpr ⟨hX (Finset.mem_filter.mp hi).1,
            (Finset.mem_filter.mp hi).2⟩)
      have d : deg s e j ≤ 26 := by unfold loss at eq; omega
      exact Nat.mul_le_mul_right _ (le_trans cap d)
  rw [flipSum,Finset.mul_sum]
  exact Finset.sum_le_sum fun j _ => per j

theorem weighted_cap (s : Finset α) (t : Finset β) (e : α→β→Bool)
    (h : Free e) (hs : s.card=750) :
    5*(excess s t e).card ≤ 26*(∑ j ∈ t, loss s e j) := by
  let X := excess s t e
  have lo : (∑ i ∈ X,(5:ℕ)) ≤ ∑ i∈X,locLoss s t e i := by
    apply Finset.sum_le_sum
    intro i hi
    have hi' := Finset.mem_filter.mp hi
    have hh := excess_local27 s t e h hs i hi'.1 hi'.2
    omega
  have H := le_trans lo (subsetLoss s X t e (Finset.filter_subset _ _))
  simpa [X,Nat.mul_comm] using H

end Local27


end

section
/- Component SignedPeel27.lean -/
open Finset
open scoped BigOperators

namespace SignedPeel27
variable {α β : Type} [DecidableEq α] [DecidableEq β]
open RowPeel

theorem bad_average (s : Finset α) (t : Finset β) (e : α→β→Bool)
    (h : Free e) (hs : s.card=593) (ht : t.card=750) :
    (∑ i ∈ s, row t e i) < 16604 := by
  have T := tangent s t e h 22
  rw [hs,ht] at T
  by_contra! W
  have WC : (16604:ℤ) ≤ ∑ i ∈ s, (row t e i:ℤ) := by exact_mod_cast W
  norm_num at T
  linarith only [T,WC]

theorem full_le (s : Finset α) (t : Finset β) (e : α→β→Bool)
    (h : Free e) (hs : s.card=750) (ht : t.card=750) :
    (∑ i ∈ s, row t e i) ≤ 20842 := by
  let hi := s.filter (fun i => 28 ≤ row t e i)
  let lo := s.filter (fun i => ¬28 ≤ row t e i)
  have H : hi.card < 593 := by
    by_contra! HH
    obtain ⟨w, ws, wc⟩ := Finset.exists_subset_card_eq HH
    have m : ∑ _i ∈ w, (28:ℕ) ≤ ∑ i ∈ w,row t e i := by
      apply Finset.sum_le_sum
      intro i hw
      exact (Finset.mem_filter.mp (ws hw)).2
    rw [Finset.sum_const, nsmul_eq_mul,wc] at m
    have b := bad_average w t e h wc ht
    omega
  have hcl : hi.card + lo.card = 750 := by
    have C := Finset.card_filter_add_card_filter_not (s:=s) (p:=fun i => 28 ≤ row t e i)
    simpa [hi,lo,hs] using C
  obtain ⟨w, wlo, wc⟩ := Finset.exists_subset_card_eq (show 157≤lo.card by omega)
  have ws : w⊆s := fun i hw => (Finset.mem_filter.mp (wlo hw)).1
  have comp : (s\w).card=593 := by rw [Finset.card_sdiff_of_subset ws,hs,wc]
  have l : (∑ i ∈ w,row t e i) ≤ 4239 := by
    have M : (∑ i ∈ w,row t e i) ≤ ∑ _i ∈ w,(27:ℕ) := by
      apply Finset.sum_le_sum
      intro i hw
      have t := (Finset.mem_filter.mp (wlo hw)).2
      omega
    simpa [Finset.sum_const,nsmul_eq_mul,wc] using M
  have b := bad_average (s\w) t e h comp ht
  have p := Finset.sum_sdiff ws (f := row t e)
  omega

theorem deficit (s : Finset α) (t : Finset β) (e : α→β→Bool)
    (h : Free e) (hs : s.card=750) (ht : t.card=750) (r : ℕ)
    (E : (∑ i ∈ s, row t e i)=20825+r) :
    (∑ i ∈ s, (27-row t e i))+r ≤ 17 := by
  have cap := full_le s t e h hs ht
  let k := 18-r
  have hk0 : 0<k := by dsimp [k]; omega
  have hk : k ≤ s.card-593 := by dsimp [k]; omega
  have hf : 27*s.card+593-k ≤ ∑ i ∈ s,row t e i := by rw [hs,E]; dsimp [k]; omega
  have M := deficit_le s (row t e) 27 593 k (by omega) hk hk0
    (fun w _ hw => by simpa using bad_average w t e h hw ht) hf (by dsimp [k]; omega)
  dsimp [k] at M
  omega

end SignedPeel27


end

section
/- Component MassCore27.lean -/
open Finset
open scoped BigOperators

namespace Mass27
open RowPeel Local27
variable {α β : Type} [DecidableEq α] [DecidableEq β]

def lowCols (s : Finset α) (t : Finset β) (e : α→β→Bool) :=
  t.filter (fun j=>deg s e j ≤27)

def colExcess (s : Finset α) (t : Finset β) (e : α→β→Bool) :=
  t.filter (fun j=>deg s e j=29)

theorem lowSigned (s : Finset α) (t : Finset β) (e : α→β→Bool)
    (hc : ∀ j∈t, deg s e j≤29) :
    (∑ j∈t,deg s e j) + (lowCols s t e).card + (∑ j∈t,loss s e j) =
      28*t.card + (colExcess s t e).card := by
  classical
  have P (j : β) (hj : j∈t) :
      deg s e j + (if deg s e j≤27 then 1 else 0) + loss s e j =
      28 + (if deg s e j=29 then 1 else 0) := by
    have q := hc j hj
    unfold loss
    split <;> split <;> omega
  have z := Finset.sum_congr (s₁:=t) rfl P
  simp only [Finset.sum_add_distrib,Finset.sum_const] at z
  have l : (∑ j∈t, (if deg s e j≤27 then (1:ℕ) else 0)) = (lowCols s t e).card := by
    unfold lowCols
    rw [Finset.card_eq_sum_ones,Finset.sum_filter]
  have x : (∑ j∈t, (if deg s e j=29 then (1:ℕ) else 0)) = (colExcess s t e).card := by
    unfold colExcess
    rw [Finset.card_eq_sum_ones,Finset.sum_filter]
  simpa only [l,x,nsmul_eq_mul,Nat.mul_comm, Nat.cast_id] using z

theorem numLow (s : Finset α) (t : Finset β) (e : α→β→Bool) (i : α) :
    row (lowCols s t e) e i + highs s t e i = row t e i := by
  have hN : ∀ j, ¬deg s e j≤27 ↔ 28≤deg s e j := by omega
  have H := Finset.card_filter_add_card_filter_not (s:=nbs t e i) (p:=fun j=>deg s e j≤27)
  simpa only [highs,nbs,Local125.nbs,lowCols,row,Finset.filter_filter,and_comm,hN] using H

theorem excess_low (s : Finset α) (t : Finset β) (e : α→β→Bool)
    (h : Free e) (hs : s.card=750) (i : α) (hi : i∈s) (hr : row t e i=29) :
    34 ≤ row (lowCols s t e) e i + locLoss s t e i := by
  have hL := excess_local27 s t e h hs i hi hr
  have hC := numLow s t e i
  omega

theorem mass (s : Finset α) (t : Finset β) (e : α→β→Bool)
    (h : Free e) (hs : s.card=750) :
    let a := ∑ j ∈ t, loss s e j
    let X := excess s t e
    max (X.card*(34-a)) (34*X.card-26*a) ≤ ∑ i ∈ X, row (lowCols s t e) e i := by
  dsimp only
  let a := ∑ j ∈ t, loss s e j
  let X := excess s t e
  have H (i : α) (hi : i∈X) : 34 ≤ row (lowCols s t e) e i + locLoss s t e i := by
    have H := Finset.mem_filter.mp hi
    exact excess_low s t e h hs i H.1 H.2
  apply max_le
  · have L (i:α) (hi:i∈X) : 34-a ≤ row (lowCols s t e) e i := by
      have Q := localLoss_le s t e i
      have E := H i hi
      dsimp [a]
      omega
    have R := Finset.sum_le_sum (s := X) fun i hi => L i hi
    simpa [X,a,Nat.mul_comm] using R
  · have R := Finset.sum_le_sum (s := X) fun i hi => H i hi
    have R' : 34*X.card ≤ (∑ i∈X,row (lowCols s t e) e i)+(∑ i∈X,locLoss s t e i) := by
      simpa only [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, Nat.cast_id, Nat.mul_comm] using R
    have U := subsetLoss s X t e (Finset.filter_subset _ _)
    change (∑ i∈X,locLoss s t e i) ≤ 26*a at U
    change 34*X.card-26*a ≤ ∑ i∈X,row (lowCols s t e) e i
    omega

theorem sameDeg (s : Finset α) (e : α→α→Bool) (sym : ∀ i j, e i j=e j i) (j:α) :
    deg s e j = row s e j := by
  apply congrArg Finset.card
  ext i
  constructor <;> intro hi
  · obtain ⟨hi, he⟩ := Finset.mem_filter.mp hi
    exact Finset.mem_filter.mpr ⟨hi,(sym j i).trans he⟩
  · obtain ⟨hi, he⟩ := Finset.mem_filter.mp hi
    exact Finset.mem_filter.mpr ⟨hi,(sym i j).trans he⟩

end Mass27


end

section
/- Component Mass27.lean -/
open Finset
open scoped BigOperators

namespace Mass27
open RowPeel Local27
variable {α : Type} [DecidableEq α]

theorem actual_tangent (s : Finset α) (e : α→α→Bool)
    (h : Free e) (sym : ∀ i j, e i j=e j i) (hs : s.card=750)
    (r : ℕ) (E : (∑ i ∈ s, row s e i)=20825+r)
    (hc : ∀ i∈s, row s e i≤29) :
    let a := ∑ j∈s, loss s e j
    let u := (excess s s e).card
    let c := 175+u-a
    let W := max (u*(34-a)) (34*u-26*a)
    ∀ p : ℕ, 2*p*W ≤ u*(u-1) + c*p*(p+1) := by
  dsimp only
  intro p
  let X := excess s s e
  let L := lowCols s s e
  let a := ∑ j∈s,loss s e j
  let u := X.card
  let c := 175+u-a
  let W := max (u*(34-a)) (34*u-26*a)
  have hcols : L.card ≤ c := by
    have H := lowSigned s s e (fun i hi => by rw [sameDeg s e sym]; exact hc i hi)
    have hx : colExcess s s e = X := by
      ext i
      simp [colExcess,X,excess,sameDeg s e sym]
    rw [sum_deg, E, hs, hx] at H
    change 20825+r+L.card+a=28*750+u at H
    dsimp [c]
    omega
  have hMass : W ≤ ∑ i∈X,row L e i := mass s s e h hs
  have b := tangent X L e h (p:ℤ)
  change 2*(p:ℤ)*(∑ i∈X,(row L e i:ℤ)) ≤
    (u:ℤ)*((u:ℤ)-1)+(L.card:ℤ)*(p:ℤ)*((p:ℤ)+1) at b
  have WM : (W:ℤ) ≤ ∑ i∈X,(row L e i:ℤ) := by exact_mod_cast hMass
  have CL : (L.card:ℤ) ≤ c := by exact_mod_cast hcols
  have bp : (0:ℤ)≤p := by omega
  have Z := le_trans (mul_le_mul_of_nonneg_left WM (mul_nonneg (by decide : 0≤(2:ℤ)) bp)) b
  have C := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right CL bp) (by omega : 0≤(p:ℤ)+1)
  have C' : (u:ℤ)*((u:ℤ)-1)+(L.card:ℤ)*(p:ℤ)*((p:ℤ)+1) ≤
      (u:ℤ)*((u:ℤ)-1)+(c:ℤ)*(p:ℤ)*((p:ℤ)+1) := by
    simpa only [add_comm] using (add_le_add_left C ((u:ℤ)*((u:ℤ)-1)))
  have ans := le_trans Z C' 
  change 2*p*W ≤ u*(u-1)+c*p*(p+1)
  by_cases hu : u=0
  · have : W = 0 := by simp [W, hu]
    simp [this]
  · have hu' : 1 ≤ u := by omega
    have hsub : ((u-1:ℕ):ℤ) = (u:ℤ)-1 := by exact Nat.cast_sub hu'
    rw [← hsub] at ans
    exact_mod_cast ans

theorem symmetric_inputs (s : Finset α) (e : α→α→Bool)
    (h : Free e) (sym : ∀ i j, e i j=e j i) (hs : s.card=750)
    (r : ℕ) (E : (∑ i ∈ s, row s e i)=20825+r) :
    let a := ∑ j∈s, loss s e j
    let u := (excess s s e).card
    let c := 175+u-a
    let W := max (u*(34-a)) (34*u-26*a)
    a+r≤17 ∧ (∀ i∈s,row s e i≤29) ∧ 5*u≤26*a ∧
    (∀ p : ℕ,2*p*W ≤ u*(u-1)+c*p*(p+1)) := by
  dsimp only
  have D := SignedPeel27.deficit s s e h hs hs r E
  have E0 : (∑ j∈s, loss s e j)+r ≤17 := by
    simpa [loss,sameDeg s e sym] using D
  have HC : ∀ i∈s,row s e i≤29 :=
    local_cap27 s s e h hs (by omega)
  exact ⟨E0,HC,weighted_cap s s e h hs,actual_tangent s e h sym hs r E HC⟩

end Mass27


end

section
/- Component LowLocal27.lean -/
open Finset
open scoped BigOperators
namespace LowLocal27
open RowPeel Local27
variable {α β : Type} [DecidableEq α] [DecidableEq β]

def weight (s : Finset α) (e : α→β→Bool) (j : β) := 28-deg s e j
def pay (s : Finset α) (t : Finset β) (e : α→β→Bool) (i : α) :=
   ∑ j∈nbs t e i, weight s e j

theorem requires (s : Finset α) (t : Finset β) (e : α→β→Bool)
    (h : Free e) (hs : s.card=750)
    (i : α) (hi : i ∈ s) (g : 28 ≤ row t e i) :
    7+27*(row t e i-28) ≤ pay s t e i := by
  let V := nbs t e i
  have P (j : β) : (27:ℤ) ≤ (deg s e j:ℤ)-1+(weight s e j:ℤ) := by
    by_cases H : deg s e j≤28
    · unfold weight
      rw [Nat.cast_sub H];omega
    · omega
  have M := Finset.sum_le_sum (s:=V) (fun j _=>P j)
  rw [Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul] at M
  have E : (∑ j ∈ V,(weight s e j:ℤ)) = (pay s t e i:ℤ) := by unfold pay; simp [V]
  rw [E] at M
  have H := Local125.stepInt s t e h i hi
  change (∑ j ∈ V,_)≤_ at H
  rw [hs] at H
  have D : 27*(row t e i:ℤ) ≤ 749 + (pay s t e i:ℤ) := by
    change (V.card:ℤ)*27 ≤ _ at M
    have w : V.card = row t e i := rfl
    rw [w] at M
    calc
      _ ≤ (∑ j ∈ V,((deg s e j:ℤ)-1)) + (pay s t e i:ℤ) := by
        simpa only [mul_comm] using M
      _ ≤ _ := by
        have H' : (∑ j ∈ V, ((deg s e j : ℤ)-1)) ≤ (749:ℤ) := by
          convert H using 1 <;> norm_num
        exact add_le_add H' le_rfl
  omega

theorem penalty (d : ℤ) (hd : 0≤d) (h : d≤27) :
    (28-d)*d ≤ 27*(28-d)-2*((28-d)-1) := by
  by_cases E:d=27
  · subst d;norm_num
  · have Q : 0≤(27-d)*(26-d) := mul_nonneg (by omega) (by omega)
    nlinarith only [Q]
end LowLocal27


end

section
/- Component LLUpper27.lean -/
open Finset
open scoped BigOperators
namespace LLUpper27
open RowPeel Local27 Mass27 LowLocal27
variable {α β : Type} [DecidableEq α] [DecidableEq β]

def lowRows (s : Finset α) (t : Finset β) (e : α→β→Bool) :=
  s.filter (fun i=>row t e i≤27)
def highRows (s : Finset α) (t : Finset β) (e : α→β→Bool) :=
  s.filter (fun i=>28≤row t e i)
def ll (s : Finset α) (t : Finset β) (e : α→β→Bool) :=
  ∑ i∈lowRows s t e, row (lowCols s t e) e i
def b (s : Finset α) (t : Finset β) (e : α→β→Bool) :=
  ∑ j∈t,loss s e j

theorem indicators (t : Finset β) (p : β→Prop) [DecidablePred p] :
    (∑ j∈t, if p j then (1:ℕ) else 0) = (t.filter p).card := by
  rw [Finset.card_eq_sum_ones,Finset.sum_filter]

theorem weight_sum (s : Finset α) (t : Finset β) (e : α→β→Bool) :
    (∑ j∈t,weight s e j) = (lowCols s t e).card+b s t e := by
  classical
  have h (j : β) :
      weight s e j = (if deg s e j≤27 then 1 else 0)+loss s e j := by
    unfold weight loss
    split <;> omega
  simp_rw [h,Finset.sum_add_distrib,indicators]
  rfl

theorem sums_split {γ : Type} [AddCommMonoid γ] (s : Finset α) (t : Finset β)
    (e : α→β→Bool) (f : α→γ) :
    (∑ i∈lowRows s t e, f i) + (∑ i∈highRows s t e, f i) = ∑ i∈s, f i := by
  classical
  have hn : ∀ i, (¬row t e i ≤27) ↔ (28≤row t e i) := by omega
  simpa only [lowRows,highRows,hn] using
    (Finset.sum_filter_add_sum_filter_not s (fun i=>row t e i≤27) (f:=f))

theorem pay_transpose (s v : Finset α) (t : Finset β) (e : α→β→Bool) :
    (∑ i∈v, pay s t e i) = ∑ j∈t,deg v e j*weight s e j := by
  unfold pay nbs Local125.nbs
  dsimp only [deg]
  simp only [Finset.sum_filter,Finset.card_eq_sum_ones,Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro i _
  by_cases h:e i j <;> simp [h]

theorem lowPays (s : Finset α) (t : Finset β) (e : α→β→Bool) :
    ll s t e ≤ ∑ i∈lowRows s t e, pay s t e i := by
  unfold ll
  rw [←sum_deg,pay_transpose]
  apply le_trans _ (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset (fun j=>deg s e j≤27) t) (fun _ _ _=>Nat.zero_le _))
  apply Finset.sum_le_sum
  intro j hj
  have H := (Finset.mem_filter.mp hj).2
  unfold weight
  have z : 1 ≤ 28-deg s e j := by omega
  simpa using Nat.mul_le_mul_left (deg (lowRows s t e) e j) z

theorem highEdges (s : Finset α) (t : Finset β) (e : α→β→Bool)
    (cap : ∀ i∈s, row t e i≤29) :
    (∑ i∈highRows s t e,row t e i) =
       28*(highRows s t e).card+(excess s t e).card := by
  classical
  have Y (i : α) (hi : i∈highRows s t e) :
      row t e i = 28 + (if row t e i=29 then 1 else 0) := by
    have H := Finset.mem_filter.mp hi
    have z := cap i H.1
    split <;> omega
  have P := Finset.sum_congr (s₁:=highRows s t e) rfl Y
  simp only [Finset.sum_add_distrib,Finset.sum_const,indicators] at P
  have Q : (highRows s t e).filter (fun i=>row t e i=29) = excess s t e := by
    ext i; simp [highRows,excess];omega
  simpa only [Q,nsmul_eq_mul,Nat.mul_comm,Nat.cast_id] using P

theorem highPayments (s : Finset α) (t : Finset β) (e : α→β→Bool)
    (h : Free e) (hs : s.card=750) (cap : ∀ i∈s,row t e i≤29) :
    7*(highRows s t e).card+27*(excess s t e).card
      ≤ ∑ i∈highRows s t e,pay s t e i := by
  classical
  have Y (i : α) (hi : i∈highRows s t e) :
      7+27*(if row t e i=29 then (1:ℕ) else 0) ≤ pay s t e i := by
    have hi' := Finset.mem_filter.mp hi
    have R := requires s t e h hs i hi'.1 hi'.2
    have M := cap i hi'.1
    by_cases E : row t e i=29
    · simpa [E] using R
    · have e' : row t e i=28 := by omega
      simpa [e'] using R
  have P := Finset.sum_le_sum (s:=highRows s t e) Y
  rw [Finset.sum_add_distrib,Finset.sum_const,←Finset.mul_sum,indicators] at P
  have Q : (highRows s t e).filter (fun i=>row t e i=29) = excess s t e := by
    ext i; simp [highRows,excess];omega
  simpa only [Q,nsmul_eq_mul,Nat.mul_comm,Nat.cast_id] using P

theorem upper_summary (s : Finset α) (t : Finset β) (e : α→β→Bool)
    (h : Free e) (hs : s.card=750) (cap : ∀ i∈s,row t e i≤29) :
    ll s t e + 7*(highRows s t e).card+27*(excess s t e).card+2*b s t e
      ≤ 27*((lowCols s t e).card+b s t e) := by
  have P (j : β) : deg s e j*weight s e j+2*loss s e j ≤ 27*weight s e j := by
    by_cases Q : deg s e j≤27
    · unfold weight loss
      have W := penalty (deg s e j:ℤ) (by positivity) (by exact_mod_cast Q)
      have T : ((28-deg s e j:ℕ):ℤ)=(28:ℤ)-(deg s e j:ℤ) := by
        rw [Nat.cast_sub (by omega)];norm_num
      have S : ((27-deg s e j:ℕ):ℤ)=(27:ℤ)-(deg s e j:ℤ) := by
        rw [Nat.cast_sub Q];norm_num
      suffices H : ((deg s e j:ℕ):ℤ)*((28-deg s e j:ℕ):ℤ)+2*((27-deg s e j:ℕ):ℤ) ≤
        27*((28-deg s e j:ℕ):ℤ) by exact_mod_cast H
      rw [T,S]
      nlinarith only [W]
    · simp [weight,loss,Nat.sub_eq_zero_of_le (show 28≤deg s e j by omega),
         Nat.sub_eq_zero_of_le (show 27≤deg s e j by omega)]
  have X := Finset.sum_le_sum (s:=t) (fun j _=>P j)
  rw [Finset.sum_add_distrib,←Finset.mul_sum,←Finset.mul_sum,weight_sum,←pay_transpose] at X
  change (∑ i∈s,pay s t e i)+2*b s t e ≤ _ at X
  rw [←sums_split s t e (pay s t e)] at X
  have Lo := lowPays s t e
  have Hi := highPayments s t e h hs cap
  omega

end LLUpper27


end

section
/- Component LLLower27.lean -/
open Finset
open scoped BigOperators

namespace LLLower27
open RowPeel
variable {α β : Type} [DecidableEq α] [DecidableEq β]

def lowRows (s : Finset α) (t : Finset β) (e : α→β→Bool) :=
  s.filter (fun i => row t e i ≤ 27)
def highRows (s : Finset α) (t : Finset β) (e : α→β→Bool) :=
  s.filter (fun i => 28 ≤ row t e i)
def lowCols (s : Finset α) (t : Finset β) (e : α→β→Bool) :=
  t.filter (fun j => deg s e j ≤ 27)
def loss (s : Finset α) (e : α→β→Bool) (j : β) := 27-deg s e j
def excess (s : Finset α) (t : Finset β) (e : α→β→Bool) :=
  s.filter (fun i => row t e i = 29)
def ll (s : Finset α) (t : Finset β) (e : α→β→Bool) :=
  ∑ i∈lowRows s t e, row (lowCols s t e) e i
def b (s : Finset α) (t : Finset β) (e : α→β→Bool) :=
  ∑ j∈t, loss s e j

def twiceF (m : ℤ) := 2*21*28*m - 750*21*22 - m*(m-1)

theorem indicators (t : Finset β) (p : β→Prop) [DecidablePred p] :
    (∑ j∈t, if p j then (1:ℕ) else 0) = (t.filter p).card := by
  rw [Finset.card_eq_sum_ones,Finset.sum_filter]

theorem highEdges (s : Finset α) (t : Finset β) (e : α→β→Bool)
    (cap : ∀ i∈s, row t e i≤29) :
    (∑ i∈highRows s t e,row t e i) =
       28*(highRows s t e).card+(excess s t e).card := by
  classical
  have Y (i : α) (hi : i∈highRows s t e) :
      row t e i = 28 + (if row t e i=29 then 1 else 0) := by
    have H := Finset.mem_filter.mp hi
    have z := cap i H.1
    split <;> omega
  have P := Finset.sum_congr (s₁:=highRows s t e) rfl Y
  simp only [Finset.sum_add_distrib,Finset.sum_const,indicators] at P
  have Q : (highRows s t e).filter (fun i=>row t e i=29) = excess s t e := by
    ext i; simp [highRows,excess];omega
  simpa only [Q,nsmul_eq_mul,Nat.mul_comm,Nat.cast_id] using P

def r2 (d : ℤ) := (d-21)*(d-22)

theorem r2_nn (d : ℤ) : 0≤r2 d := by
  unfold r2
  by_cases H: 22≤d
  · exact mul_nonneg (by omega) (by omega)
  · exact mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)

theorem local_r2 (d : ℤ) : 2*(d-22)≤r2 d := by
  have Q : 0≤(d-22)*(d-23) := by
    by_cases H: 23≤d
    · exact mul_nonneg (by omega) (by omega)
    · exact mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
  unfold r2
  nlinarith only [Q]

theorem colSplit (s : Finset α) (t : Finset β) (e : α→β→Bool) (j : β) :
    deg s e j = deg (lowRows s t e) e j+deg (highRows s t e) e j := by
  have hn : ∀ i, (¬row t e i≤27) ↔ (28≤row t e i) := by omega
  have H := Finset.card_filter_add_card_filter_not
    (s:=s.filter (fun i=>e i j)) (p:=fun i=>row t e i≤27)
  simpa only [highRows,lowRows,deg,Finset.filter_filter,and_comm,hn] using H.symm

theorem col_subtotal (s : Finset α) (t : Finset β) (e : α→β→Bool) :
    (∑ j∈lowCols s t e, loss s e j) = b s t e := by
  unfold lowCols b
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro j _
  split
  · rfl
  · unfold loss
    omega

theorem high_r2_bound (s : Finset α) (t : Finset β) (e : α→β→Bool)
    (hf : Free e) (ht : t.card=750) (cap : ∀ i∈s,row t e i≤29) :
    (∑ j∈t,r2 (deg (highRows s t e) e j)) ≤
      -twiceF (highRows s t e).card - 42*(excess s t e).card := by
  let V := highRows s t e
  have formula (j : β) : r2 (deg V e j) =
      (deg V e j:ℤ)*((deg V e j:ℤ)-1)-42*(deg V e j:ℤ)+462 := by
    unfold r2
    ring
  have W := pairBudgetInt V t e hf
  have E := highEdges s t e cap
  have M : (∑ j∈t,(deg V e j:ℤ)) = 28*(V.card:ℤ)+(excess s t e).card := by
    have T := sum_deg V t e
    change ∑ i ∈ V,_ = _ at E
    rw [←T] at E
    exact_mod_cast E
  change (∑ j∈t,r2 (deg V e j)) ≤ _ 
  simp_rw [formula]
  rw [Finset.sum_add_distrib,Finset.sum_sub_distrib,←Finset.mul_sum,Finset.sum_const,nsmul_eq_mul,M,ht]
  change _ ≤ -twiceF V.card - _
  unfold twiceF
  push_cast
  nlinarith only [W]

theorem low_r2_summands (s : Finset α) (t : Finset β) (e : α→β→Bool) :
    10*((lowCols s t e).card:ℤ) ≤
       2*(ll s t e:ℤ)+2*(b s t e:ℤ)
        +∑ j∈lowCols s t e,r2 (deg (highRows s t e) e j) := by
  have P (j : β) (hj : j∈lowCols s t e) :
      (10:ℤ) ≤ 2*(deg (lowRows s t e) e j:ℤ)+2*(loss s e j:ℤ)
         +r2 (deg (highRows s t e) e j) := by
    have O := local_r2 (deg (highRows s t e) e j)
    have hc := (Finset.mem_filter.mp hj).2
    have H : (deg s e j:ℤ) = (deg (lowRows s t e) e j:ℤ)+(deg (highRows s t e) e j:ℤ) := by
      exact_mod_cast colSplit s t e j
    have S : (loss s e j:ℤ)=27-(deg s e j:ℤ) := by
      unfold loss
      rw [Nat.cast_sub hc];norm_num
    rw [S,H]
    linarith only [O]
  have M := Finset.sum_le_sum (s:=lowCols s t e) P
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul,
    ←Finset.mul_sum,←Finset.mul_sum] at M
  have X : (∑ j∈lowCols s t e,(deg (lowRows s t e) e j:ℤ))=(ll s t e:ℤ) := by
    unfold ll
    exact_mod_cast sum_deg (lowRows s t e) (lowCols s t e) e
  have Y : (∑ j∈lowCols s t e,(loss s e j:ℤ))=(b s t e:ℤ) := by
    exact_mod_cast col_subtotal s t e
  rw [X,Y] at M
  simpa only [mul_comm] using M

theorem lower_summary (s : Finset α) (t : Finset β) (e : α→β→Bool)
    (hf : Free e) (ht : t.card=750) (cap : ∀ i∈s,row t e i≤29) :
    10*((lowCols s t e).card:ℤ)-2*(b s t e:ℤ)
       +twiceF (highRows s t e).card + 42*(excess s t e).card
       ≤ 2*(ll s t e:ℤ) := by
  have M := low_r2_summands s t e
  have N := high_r2_bound s t e hf ht cap
  have B := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset (fun j=>deg s e j≤27) t)
    (fun j _ _=>r2_nn (deg (highRows s t e) e j))
  change (∑ j∈lowCols s t e,_)≤(∑ j∈t,_) at B
  linarith only [M,N,B]

variable {γ : Type} [DecidableEq γ]

theorem symCol (s : Finset γ) (e : γ→γ→Bool) (sym : ∀ i j,e i j=e j i) :
    ∀ i, deg s e i=row s e i := by
  intro i
  change (s.filter fun j=>e j i).card=(s.filter fun j=>e i j).card
  apply congrArg Finset.card; ext j; simp only [Finset.mem_filter];rw [sym i j]

/-- The actual lower bound is tight, so every low column sees exactly four low rows. -/
theorem low_exact_four (s : Finset γ) (e : γ→γ→Bool)
    (hf : Free e) (sym : ∀ i j,e i j=e j i)
    (hs : s.card=750) (cA : ∀ i∈s, row s e i=27 ∨ row s e i=28)
    (LC : (lowCols s s e).card=175) (HC : (highRows s s e).card=575)
    (ll0 : ll s s e=700) :
    ∀ j ∈ lowCols s s e, deg (lowRows s s e) e j=4 := by
  let L := lowCols s s e
  let A := lowRows s s e
  let H := highRows s s e
  have cp : ∀ i∈s,row s e i≤29 := fun i hi=>by obtain O:=cA i hi;omega
  have u : (excess s s e).card = 0 := by
    apply Finset.card_eq_zero.mpr
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro i hi
    obtain ⟨h1,h2⟩ := Finset.mem_filter.mp hi
    have h := cA i h1
    omega
  have rsum := high_r2_bound s s e hf hs cp
  rw [HC,u] at rsum
  norm_num [twiceF] at rsum
  have rlo := Finset.sum_le_sum_of_subset_of_nonneg
    (show L ⊆ s from Finset.filter_subset _ _) (fun j _ _=>r2_nn (deg H e j))
  have bound : (∑ j∈L,r2 (deg H e j))≤350 := le_trans rlo rsum
  have xcols : (∑ j∈L,(deg A e j:ℤ))=700 := by
    have w := sum_deg A L e
    change ∑ j∈L,deg A e j = ll s s e at w
    rw [ll0] at w
    exact_mod_cast w
  let err (j : γ) : ℤ := 2*(deg A e j:ℤ)+r2 (deg H e j)-10
  have elem (j : γ) (hj : j ∈ L) :
      err j=((deg H e j:ℤ)-22)*((deg H e j:ℤ)-23) := by
    have h := Finset.mem_filter.mp hj
    have q := cA j h.1
    rw [←symCol s e sym j] at q
    have full : deg s e j=27 := by omega
    have sep := colSplit s s e j
    rw [full] at sep
    have z : (deg A e j:ℤ)+(deg H e j:ℤ)=27 := by
      exact_mod_cast sep.symm
    unfold err r2
    nlinarith only [z]
  have enon (j : γ) (hj : j∈L) : 0≤err j := by
    rw [elem j hj]
    by_cases z: 23≤deg H e j
    · exact mul_nonneg (by omega) (by omega)
    · exact mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
  have tot : (∑ j∈L,err j)≤0 := by
    unfold err
    rw [Finset.sum_sub_distrib,Finset.sum_add_distrib,←Finset.mul_sum,Finset.sum_const,nsmul_eq_mul,xcols]
    change _ - (L.card:ℤ)*10≤_
    change L.card=175 at LC
    rw [LC]
    norm_num
    linarith only [bound]
  have lower (j : γ) (hj : j∈L) : 4≤deg A e j := by
    have m := Finset.single_le_sum enon hj
    have eq : err j=0 := by have N := enon j hj;omega
    rw [elem j hj] at eq
    have eq' := mul_eq_zero.mp eq
    have full : deg s e j=27 := by
      have h := Finset.mem_filter.mp hj
      have q := cA j h.1
      rw [←symCol s e sym j] at q
      omega
    have sep := colSplit s s e j
    rw [full] at sep
    change 27=deg A e j+deg H e j at sep
    rcases eq' with h|h <;> omega
  intro j hj
  let diff (j : γ) : ℤ := (deg A e j:ℤ)-4
  have total : (∑ x∈L,diff x)=0 := by
    unfold diff
    rw [Finset.sum_sub_distrib,xcols,Finset.sum_const,nsmul_eq_mul]
    change L.card=175 at LC
    rw [LC]
    norm_num
  have D := Finset.single_le_sum (fun j hj=>show 0≤diff j by have N:=lower j hj;unfold diff;omega) hj
  have W := lower j hj
  rw [total] at D
  unfold diff at D
  change deg A e j=4
  omega

theorem matching_low_sets (s : Finset γ) (e : γ→γ→Bool)
    (sym : ∀ i j,e i j=e j i) : lowRows s s e=lowCols s s e := by
  ext i
  simp only [lowRows,lowCols,Finset.mem_filter]
  rw [symCol s e sym]

theorem low_row_exact_four (s : Finset γ) (e : γ→γ→Bool)
    (hf : Free e) (sym : ∀ i j,e i j=e j i)
    (hs : s.card=750) (D : ∀ i∈s, row s e i=27 ∨ row s e i=28)
    (LC : (lowCols s s e).card=175) (HC : (highRows s s e).card=575)
    (ll0 : ll s s e=700) (i : γ) (hi : i∈lowRows s s e) :
    row (lowRows s s e) e i=4 := by
  rw [←symCol (lowRows s s e) e sym]
  apply low_exact_four s e hf sym hs D LC HC ll0
  rwa [←matching_low_sets s e sym]

/-- The forced degree pattern gives the exact low and high populations. -/
theorem population (s : Finset γ) (e : γ→γ→Bool) (sym : ∀ i j,e i j=e j i)
    (hs : s.card=750) (E : (∑ i∈s,row s e i:ℕ)=20825)
    (D : ∀ i∈s, row s e i=27 ∨ row s e i=28) :
    (lowCols s s e).card=175 ∧ (highRows s s e).card=575 := by
  have hneg : ∀ i, (¬row s e i≤27) ↔ 28≤row s e i := by omega
  have hcards := Finset.card_filter_add_card_filter_not (s:=s) (p:=fun i=>row s e i≤27)
  simp only [hneg,hs] at hcards
  have hsplit := Finset.sum_filter_add_sum_filter_not s (fun i => row s e i ≤ 27) (f := fun i => row s e i)
  simp only [hneg,E] at hsplit
  have hlo : (∑ i∈lowRows s s e,row s e i) = 27*(lowRows s s e).card := by
    calc
      _ = ∑ i∈lowRows s s e, (27 : ℕ) := by
        apply Finset.sum_congr rfl
        intro i hi
        obtain ⟨hi,hd⟩ := Finset.mem_filter.mp hi
        have d := D i hi
        omega
      _ = _ := by simp [Nat.mul_comm]
  have hhi : (∑ i∈highRows s s e,row s e i) = 28*(highRows s s e).card := by
    calc
      _ = ∑ i∈highRows s s e, (28 : ℕ) := by
        apply Finset.sum_congr rfl
        intro i hi
        obtain ⟨hi,hd⟩ := Finset.mem_filter.mp hi
        have d := D i hi
        omega
      _ = _ := by simp [Nat.mul_comm]
  change (lowRows s s e).card + (highRows s s e).card = 750 at hcards
  change (∑ i∈lowRows s s e,row s e i)+(∑ i∈highRows s s e,row s e i)=20825 at hsplit
  rw [hlo,hhi] at hsplit
  rw [←matching_low_sets s e sym]
  omega

theorem low_lower700 (s : Finset γ) (e : γ→γ→Bool)
    (hf : Free e) (sym : ∀ i j,e i j=e j i)
    (hs : s.card=750) (E : (∑ i∈s,row s e i:ℕ)=20825)
    (D : ∀ i∈s, row s e i=27 ∨ row s e i=28) :
    700 ≤ ll s s e := by
  obtain ⟨L,H⟩ := population s e sym hs E D
  have cp : ∀ i∈s, row s e i≤29 := fun i hi=>by have Q := D i hi; omega
  have x0 : (excess s s e).card=0 := by
    apply Finset.card_eq_zero.mpr
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro i hi
    obtain ⟨hi,h⟩ := Finset.mem_filter.mp hi
    have Q := D i hi
    omega
  have b0 : b s s e=0 := by
    unfold b
    apply Finset.sum_eq_zero
    intro j hj
    rw [loss,symCol s e sym j]
    have Q := D j hj
    omega
  have W := lower_summary s s e hf hs cp
  rw [L,H,x0,b0] at W
  norm_num [twiceF] at W
  omega

end LLLower27


end

section
/- Component SmallQ.lean -/
namespace A352801Small

def mass (a u : ℕ) : ℕ := max (u*(34-a)) (34*u-26*a)
def cols (a u : ℕ) : ℕ := 175+u-a
def slope (a u : ℕ) : ℕ := mass a u / cols a u

def tangentHolds (a u : ℕ) : Prop :=
  let p := slope a u
  2*p*mass a u ≤ u*(u-1) + cols a u*p*(p+1)

instance (a u : ℕ) : Decidable (tangentHolds a u) := by
  unfold tangentHolds
  infer_instance

def gap2 (a u : ℕ) : ℤ :=
  (a:ℤ)*(33-a) + (u:ℤ)*(2*a+11-u)

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
theorem finite_gap : ∀ a : Fin 18, ∀ u : Fin 89,
    5*u.val ≤ 26*a.val → tangentHolds a.val u.val →
      a.val+u.val=0 ∨ 0 < gap2 a.val u.val := by
  decide

theorem rigidity (a u r : ℕ)
    (ha : a+r ≤ 17) (hu : 5*u ≤ 26*a)
    (ht : tangentHolds a u)
    (hg : gap2 a u + (r:ℤ)*(85-r-2*a+2*u) ≤ 0) :
    a = 0 ∧ u = 0 ∧ r = 0 := by
  have haFin : a < 18 := by omega
  have huFin : u < 89 := by omega
  have hR : 0 < (85 : ℤ)-r-2*a+2*u := by omega
  have hM : 0 ≤ (r:ℤ)*(85-r-2*a+2*u) := mul_nonneg (by omega) hR.le
  rcases finite_gap ⟨a,haFin⟩ ⟨u,huFin⟩ hu ht with h | h
  · change a + u = 0 at h
    have hA : a = 0 := by omega
    have hU : u = 0 := by omega
    subst a
    subst u
    constructor
    · rfl
    constructor
    · rfl
    by_contra h
    simp [gap2] at hg
    have hpos : 0 < (r:ℤ)*(85-r) := mul_pos (by omega) (by omega)
    omega
  · exact False.elim ((not_lt_of_ge hg) (add_pos_of_pos_of_nonneg h hM))

end A352801Small


end

section
/- Component Q27Scalar.lean -/
namespace A352801Small

def deficit (r : ℕ) : ℤ := 175 - (r : ℤ)
def high (a u r : ℕ) : ℤ := 575 + (r : ℤ) + a - u
def f2 (H : ℤ) : ℤ :=
  2 * 21 * 28 * H - 750 * 21 * 22 - H * (H-1)

theorem q27_from_ll (a u r : ℕ) (L : ℤ)
    (ha : a+r ≤ 17) (hu : 5*u ≤ 26*a) (ht : tangentHolds a u)
    (hUp : L ≤ 27*(deficit r+(u:ℤ))-2*a-7*(high a u r)-27*u)
    (hLo : 10*(deficit r+(u:ℤ))-12*a+f2 (high a u r)+42*u ≤ 2*L) :
    a=0 ∧ u=0 ∧ r=0 ∧ L=700 := by
  have hEq :
      (10*(deficit r+(u:ℤ))-12*a+f2 (high a u r)+42*u) -
      2*(27*(deficit r+(u:ℤ))-2*a-7*(high a u r)-27*u) =
      gap2 a u + (r:ℤ)*(85-r-2*a+2*u) := by
    unfold deficit high f2 gap2
    ring
  have hg : gap2 a u + (r:ℤ)*(85-r-2*a+2*u) ≤ 0 := by
    rw [← hEq]
    linarith
  obtain ⟨rfl,rfl,rfl⟩ := rigidity a u r ha hu ht hg
  norm_num [deficit,high,f2] at hUp hLo ⊢
  omega

end A352801Small


end

section
/- Component Q27Glue.lean -/
open Finset
open scoped BigOperators
namespace A352801Small
open RowPeel Local27

variable {α : Type} [DecidableEq α]

theorem all_regular (s : Finset α) (e : α→α→Bool)
    (hf : Free e) (sym : ∀ i j, e i j=e j i) (hs : s.card=750)
    (r : ℕ) (E : (∑ i∈s,row s e i)=20825+r) :
    r=0 ∧ (∀ i∈s,row s e i=27 ∨ row s e i=28) ∧
    (Mass27.lowCols s s e).card=175 ∧ (LLUpper27.highRows s s e).card=575 ∧
    LLUpper27.ll s s e=700 := by
  let a := ∑ j∈s, loss s e j
  let u := (excess s s e).card
  let l := (Mass27.lowCols s s e).card
  let h := (LLUpper27.highRows s s e).card
  let L := LLUpper27.ll s s e
  obtain ⟨ha, hcap, hu, hta⟩ := Mass27.symmetric_inputs s e hf sym hs r E
  change a+r≤17 at ha
  change 5*u≤26*a at hu
  have ht : tangentHolds a u := by
    unfold tangentHolds
    exact hta (slope a u)
  have hcCap : ∀ i∈s,deg s e i≤29 := by
    intro i hi
    rw [Mass27.sameDeg s e sym]
    exact hcap i hi
  have vEq : Mass27.colExcess s s e = excess s s e := by
    ext i
    simp [Mass27.colExcess,excess,Mass27.sameDeg s e sym]
  have lowEq : LLUpper27.lowRows s s e = Mass27.lowCols s s e := by
    ext i
    simp [LLUpper27.lowRows,Mass27.lowCols,Mass27.sameDeg s e sym]
  have colN : 20825+r+l+a = 21000+u := by
    have H := Mass27.lowSigned s s e hcCap
    rw [sum_deg, E, hs, vEq] at H
    change 20825+r+l+a = 28*750+u at H
    exact H
  have highN : l+h=750 := by
    have hN : ∀ i, (¬ row s e i ≤ 27) ↔ 28 ≤ row s e i := fun _ => by omega
    have T := Finset.card_filter_add_card_filter_not (s:=s) (fun i=>row s e i≤27)
    simp only [hN] at T
    change (LLUpper27.lowRows s s e).card+h=s.card at T
    rw [lowEq,hs] at T
    exact T
  have loInt : (l:ℤ) = deficit r + (u:ℤ) - a := by
    unfold deficit
    omega
  have hiInt : (h:ℤ) = high a u r := by
    unfold high
    omega
  have upN : L+7*h+27*u+2*a≤27*(l+a) :=
    LLUpper27.upper_summary s s e hf hs hcap
  have upZ : (L:ℤ)+7*h+27*u+2*a≤27*((l:ℤ)+a) := by exact_mod_cast upN
  have loZ : 10*(l:ℤ)-2*a+f2 (h:ℤ)+42*u≤2*(L:ℤ) := by
    have I := LLLower27.lower_summary s s e hf hs hcap
    change 10*(l:ℤ)-2*a+f2 (h:ℤ)+42*u≤2*(L:ℤ) at I
    exact I
  rw [loInt,hiInt] at upZ loZ
  have upI : (L:ℤ) ≤ 27*(deficit r+(u:ℤ))-2*a-7*(high a u r)-27*u := by
    linarith only [upZ]
  have loI : 10*(deficit r+(u:ℤ))-12*a+f2 (high a u r)+42*u ≤ 2*(L:ℤ) := by
    linarith only [loZ]
  obtain ⟨a0,u0,r0,L0⟩ := q27_from_ll a u r L ha hu ht upI loI
  have degs : ∀ i∈s,row s e i=27 ∨ row s e i=28 := by
    intro i hi
    have B : loss s e i ≤ a := Finset.single_le_sum (f:=loss s e) (fun _ _=>Nat.zero_le _) hi
    have le : 27≤row s e i := by
      rw [a0,loss,Mass27.sameDeg s e sym] at B
      omega
    have ne : row s e i≠29 := by
      intro he
      have m : i ∈ excess s s e := by simp [excess,hi,he]
      have hp : 0 < (excess s s e).card := Finset.card_pos.mpr ⟨i,m⟩
      change 0 < u at hp
      omega
    have C := hcap i hi
    omega
  refine ⟨r0,degs,?_,?_,by exact_mod_cast L0⟩
  · change l=175
    omega
  · change h=575
    omega

end A352801Small


end

section
/- Component NoCommon.lean -/
open Finset
open scoped BigOperators

namespace NoCommon
open RowPeel Local125
variable {α : Type} [DecidableEq α]

theorem no_common_budget (s : Finset α) (e : α→α→Bool)
    (h : Free e) (i k : α) (hi : i∈s) (hk : k∈s) (ne : i≠k)
    (none : ¬ ∃ j∈s,e i j=true ∧ e k j=true) :
    (∑ j∈nbs s e i, (deg s e j-1)) ≤ s.card-2 := by
  let js := nbs s e i
  let Q := js.sigma (fun j=>(s.filter (fun k=>e k j)).erase i)
  let f : (Σ _ : α, α) → α := fun x=>x.2
  have hd (j : α) (hj : j∈js) : i∈s.filter (fun k=>e k j) :=
    Finset.mem_filter.mpr ⟨hi,(Finset.mem_filter.mp hj).2⟩
  have fmaps : Set.MapsTo f ↑Q ↑((s.erase i).erase k) := by
    rintro ⟨j,l⟩ hx
    obtain ⟨uj,hl⟩ := Finset.mem_sigma.mp hx
    obtain ⟨lni,le⟩ := Finset.mem_erase.mp hl
    obtain ⟨ls,el⟩ := Finset.mem_filter.mp le
    obtain ⟨jS,ij⟩ := Finset.mem_filter.mp uj
    have nk : l≠k := by
      intro E;subst l
      exact none ⟨j,jS,ij,el⟩
    exact Finset.mem_erase.mpr ⟨nk,Finset.mem_erase.mpr ⟨lni,ls⟩⟩
  have finj : Set.InjOn f ↑Q := by
    rintro ⟨j,l⟩ hj ⟨j',l'⟩ hj' F
    change l=l' at F
    subst l'
    obtain ⟨a,b⟩ := Finset.mem_sigma.mp hj
    obtain ⟨a',b'⟩ := Finset.mem_sigma.mp hj'
    obtain ⟨ln,le⟩ := Finset.mem_erase.mp b
    obtain ⟨_,le'⟩ := Finset.mem_erase.mp b'
    have H : j=j' := by
      by_contra N
      exact h l i j j' ln N ⟨(Finset.mem_filter.mp le).2,(Finset.mem_filter.mp le').2,
         (Finset.mem_filter.mp a).2,(Finset.mem_filter.mp a').2⟩
    subst j'
    rfl
  have size := Finset.card_le_card_of_injOn f fmaps finj
  have ck : k∈s.erase i := Finset.mem_erase.mpr ⟨ne.symm,hk⟩
  rw [Finset.card_erase_of_mem ck,Finset.card_erase_of_mem hi] at size
  have Qs : Q.card=∑ j∈nbs s e i,(deg s e j-1) := by
    simp only [Q,Finset.card_sigma,js]
    apply Finset.sum_congr rfl
    intro j hj
    rw [Finset.card_erase_of_mem (hd j hj)]
  rw [Qs] at size
  omega


end NoCommon


end

section
/- Component High27.lean -/
open Finset
open scoped BigOperators

namespace A352801Small
open RowPeel Local27 Mass27 LowLocal27 LLUpper27
variable {α : Type} [DecidableEq α]

theorem weight_indicator (s : Finset α) (e : α→α→Bool)
    (D : ∀ j∈s,deg s e j=27 ∨ deg s e j=28) (j : α) (hj : j∈s) :
    weight s e j = if deg s e j≤27 then 1 else 0 := by
  rcases D j hj with allOnesZ|allOnesZ <;> simp [weight,allOnesZ]

theorem pay_eq_low (s : Finset α) (e : α→α→Bool)
    (D : ∀ j∈s,deg s e j=27 ∨ deg s e j=28) (i : α) :
    pay s s e i=row (lowCols s s e) e i := by
  unfold pay
  have T := Finset.sum_congr (s₁:=nbs s e i) rfl
    (fun j hj => weight_indicator s e D j (Finset.mem_filter.mp hj).1)
  rw [indicators] at T
  change _=((nbs s e i).filter (fun j=>deg s e j≤27)).card at T
  simpa [nbs,Local125.nbs,lowCols,row,Finset.filter_filter,and_comm] using T

theorem high_pay_exact_seven (s : Finset α) (e : α→α→Bool)
    (hf : Free e) (sym : ∀ i j,e i j=e j i)
    (hs : s.card=750) (degrees : ∀ i∈s,row s e i=27 ∨ row s e i=28)
    (l : (Mass27.lowCols s s e).card=175) (r : (highRows s s e).card=575)
    (ll0 : ll s s e=700) :
    ∀ i∈highRows s s e,pay s s e i=7 := by
  let R := highRows s s e
  have D : ∀ j∈s,deg s e j=27 ∨ deg s e j=28 := by
    intro j hj;rw [Mass27.sameDeg s e sym];exact degrees j hj
  have PE (j : α) (hj : j∈s) : deg s e j * weight s e j =
      27*(if deg s e j≤27 then 1 else 0) := by
    rcases D j hj with allOnesZ|allOnesZ <;> norm_num [weight,allOnesZ]
  have T := pay_transpose s s s e
  have W := Finset.sum_congr (s₁:=s) rfl PE
  rw [←Finset.mul_sum,indicators] at W
  rw [W] at T
  change (∑ i∈s,pay s s e i)=27*(lowCols s s e).card at T
  rw [l] at T
  have L : (∑ i∈lowRows s s e,pay s s e i)=ll s s e := by
    unfold ll
    apply Finset.sum_congr rfl
    intro i _
    exact pay_eq_low s e D i
  have Q := sums_split s s e (pay s s e)
  rw [L,ll0,T] at Q
  change 700+(∑ i∈R,pay s s e i)=27*175 at Q
  have const (i : α) (hi : i∈R) : 7≤pay s s e i := by
    have I := Finset.mem_filter.mp hi
    have K := requires s s e hf hs i I.1 I.2
    omega
  let d (i : α) : ℤ := (pay s s e i:ℤ)-7
  have C : (∑ i∈R,d i)=0 := by
    unfold d
    rw [Finset.sum_sub_distrib,Finset.sum_const,nsmul_eq_mul]
    have U : (∑ i∈R,(pay s s e i:ℤ))=4025 := by
      have U' : (∑ i∈R,pay s s e i)=4025 := by omega
      exact_mod_cast U'
    rw [U]
    change R.card=575 at r
    rw [r];norm_num
  intro i hi
  have K := Finset.single_le_sum (fun k hk=>show 0≤d k by have z:=const k hk;unfold d;omega) hi
  rw [C] at K
  unfold d at K
  have V := const i hi
  omega

theorem high_step_tight (s : Finset α) (e : α→α→Bool)
    (hf : Free e) (sym : ∀ i j,e i j=e j i)
    (hs : s.card=750) (degrees : ∀ i∈s,row s e i=27 ∨ row s e i=28)
    (l : (Mass27.lowCols s s e).card=175) (r : (highRows s s e).card=575)
    (ll0 : ll s s e=700)
    (i : α) (hi : i∈highRows s s e) :
    (∑ j∈nbs s e i,(deg s e j-1))=749 := by
  have hp := high_pay_exact_seven s e hf sym hs degrees l r ll0 i hi
  have I := Finset.mem_filter.mp hi
  have S : row s e i=28 := by
    have k := degrees i I.1
    omega
  have D : ∀ j∈s,deg s e j=27 ∨ deg s e j=28 := by
    intro j hj;rw [Mass27.sameDeg s e sym]; exact degrees j hj
  have Q (j : α) (hj : j∈nbs s e i) : (deg s e j-1)+weight s e j=27 := by
    rcases D j (Finset.mem_filter.mp hj).1 with H|H <;> norm_num [H,weight]
  have M := Finset.sum_congr (s₁:=nbs s e i) rfl Q
  simp only [Finset.sum_add_distrib,Finset.sum_const] at M
  change _ +pay s s e i =_ at M
  rw [hp] at M
  simpa [nbs,S,Nat.mul_comm] using (show (∑ j∈nbs s e i, (deg s e j-1))=749 by
    change _ + 7 = (row s e i)*27 at M
    rw [S] at M
    omega)

theorem high_pair_27 (s : Finset α) (e : α→α→Bool)
    (hf : Free e) (sym : ∀ i j,e i j=e j i) (hs : s.card=750)
    (degrees : ∀ i∈s,row s e i=27 ∨ row s e i=28)
    (l : (Mass27.lowCols s s e).card=175) (r : (highRows s s e).card=575)
    (ll0 : ll s s e=700) (i k : α) (hi : i∈highRows s s e) (hk : k∈s) (ne : i≠k) :
    ∃ j∈s,e i j=true ∧ e k j=true := by
  by_contra N
  have B := NoCommon.no_common_budget s e hf i k (Finset.mem_filter.mp hi).1 hk ne N
  change (∑ j∈Local27.nbs s e i, (deg s e j-1)) ≤ s.card-2 at B
  have T := high_step_tight s e hf sym hs degrees l r ll0 i hi
  omega
end A352801Small


end

section
/- Component Bridge.lean -/
namespace A352801Disproof
open OMA.S_oeis_a352801

theorem refute_of_separation (n t : ℕ) (hn : 1 ≤ n)
    (W : Finset (Fin n × Fin n)) (hW : RectFree W) (hcard : W.card = t)
    (hSymm : ∀ S : Finset (Fin n × Fin n), Symm S → RectFree S → S.card < t) :
    ¬ (type_of% @OMA.S_oeis_a352801.main) := by
  classical
  let feasible : Finset ℕ :=
    (Finset.univ.filter fun S : Finset (Fin n × Fin n) => RectFree S).image Finset.card
  have belongs (k : ℕ) :
      k ∈ feasible ↔ ∃ S : Finset (Fin n × Fin n), RectFree S ∧ S.card = k := by
    simp only [feasible, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
  have hmem : t ∈ feasible := (belongs t).2 ⟨W, hW, hcard⟩
  have hne : feasible.Nonempty := ⟨t, hmem⟩
  let m := feasible.max' hne
  have hm : m ∈ feasible := Finset.max'_mem feasible hne
  have havg : IsGreatest
      {k : ℕ | ∃ S : Finset (Fin n × Fin n), RectFree S ∧ S.card = k} m := by
    refine ⟨(belongs m).1 hm, ?_⟩
    intro k hk
    exact Finset.le_max' feasible k ((belongs k).2 hk)
  intro all
  obtain ⟨S, hs, hr, he⟩ := ((all n hn m).2 havg).1
  have hlt : m < t := by
    rw [← he]
    exact hSymm S hs hr
  exact (not_lt_of_ge (Finset.le_max' feasible t hmem)) hlt

end A352801Disproof

namespace A352801Disproof
open OMA.S_oeis_a352801

def onesOf {n : ℕ} (A : Fin n → Fin n → Bool) : Finset (Fin n × Fin n) :=
  Finset.univ.filter (fun p => A p.1 p.2 = true)

@[simp] theorem mem_onesOf {n : ℕ} {A : Fin n → Fin n → Bool} {i j : Fin n} :
    (i, j) ∈ onesOf A ↔ A i j = true := by
  simp [onesOf]

theorem rectFree_onesOf_of_unique {n : ℕ} {A : Fin n → Fin n → Bool}
    (h : ∀ i i' j j' : Fin n, i ≠ i' →
       A i j = true → A i' j = true → A i j' = true → A i' j' = true → j = j') :
    RectFree (onesOf A) := by
  intro i i' j j' hii hjj hn
  rcases hn with ⟨a, b, c, d⟩
  exact hjj (h i i' j j' hii
    (mem_onesOf.mp a) (mem_onesOf.mp c) (mem_onesOf.mp b) (mem_onesOf.mp d))

theorem card_contradiction {n t : ℕ} (hn : 1 ≤ n)
    {A : Fin n → Fin n → Bool}
    (h : ∀ i i' j j' : Fin n, i ≠ i' →
       A i j = true → A i' j = true → A i j' = true → A i' j' = true → j = j')
    (hcard : (onesOf A).card = t)
    (hSymm : ∀ S : Finset (Fin n × Fin n), Symm S → RectFree S → S.card < t) :
    ¬ (type_of% @OMA.S_oeis_a352801.main) :=
  refute_of_separation n t hn (onesOf A) (rectFree_onesOf_of_unique h) hcard hSymm

end A352801Disproof


end

section
/- Component Supports.lean -/
namespace A352801Disproof
open OMA.S_oeis_a352801

def rowSupport {n : ℕ} (S : Finset (Fin n × Fin n)) (i : Fin n) : Finset (Fin n) :=
  Finset.univ.filter (fun j => (i,j) ∈ S)

@[simp] theorem mem_rowSupport {n : ℕ} {S : Finset (Fin n × Fin n)} {i j : Fin n} :
    j ∈ rowSupport S i ↔ (i,j) ∈ S := by simp [rowSupport]

theorem support_symm {n : ℕ} {S : Finset (Fin n × Fin n)} (h : Symm S) (i j : Fin n) :
    j ∈ rowSupport S i ↔ i ∈ rowSupport S j := by
  simpa using h i j

theorem support_rectFree_iff {n : ℕ} {S : Finset (Fin n × Fin n)} :
    RectFree S ↔ ∀ i i' : Fin n, i ≠ i' → ((rowSupport S i) ∩ (rowSupport S i')).card ≤ 1 := by
  constructor
  · intro h i i' hi
    refine Finset.card_le_one_iff.2 ?_
    intro j j' hj hj'
    simp only [Finset.mem_inter, mem_rowSupport] at hj hj'
    by_contra hne
    exact h i i' j j' hi hne ⟨hj.1, hj'.1, hj.2, hj'.2⟩
  · intro h i i' j j' hi hj hn
    rcases hn with ⟨e11,e12,e21,e22⟩
    apply hj
    exact (Finset.card_le_one_iff.1 (h i i' hi))
      (Finset.mem_inter.2 ⟨mem_rowSupport.2 e11, mem_rowSupport.2 e21⟩)
      (Finset.mem_inter.2 ⟨mem_rowSupport.2 e12, mem_rowSupport.2 e22⟩)

theorem card_eq_rowSum {n : ℕ} (S : Finset (Fin n × Fin n)) :
    S.card = ∑ i : Fin n, (rowSupport S i).card := by
  classical
  rw [Finset.card_eq_sum_card_fiberwise
    (f := Prod.fst) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
  apply Finset.sum_congr rfl
  intro i _
  let emb : Fin n ↪ Fin n × Fin n :=
    ⟨fun j => (i,j), by intro a b h; exact congrArg Prod.snd h⟩
  have hem : (rowSupport S i).map emb = S.filter (fun p => p.1 = i) := by
    ext p
    rcases p with ⟨x,y⟩
    simp only [Finset.mem_map, Finset.mem_filter, mem_rowSupport]
    constructor
    · rintro ⟨j,hj,h⟩
      change (i,j) = (x,y) at h
      cases h
      exact ⟨hj,rfl⟩
    · rintro ⟨hp,hi⟩
      subst x
      exact ⟨y,hp,rfl⟩
  simp [← hem]

end A352801Disproof


end

section
/- Component MatrixOfSupport.lean -/
namespace A352801Disproof
open OMA.S_oeis_a352801 Matrix

def matrixOfOnes {n : ℕ} (S : Finset (Fin n × Fin n)) : Matrix (Fin n) (Fin n) ℤ :=
  fun i j => if (i,j) ∈ S then 1 else 0

theorem matrixOfOnes_bit {n : ℕ} (S : Finset (Fin n × Fin n)) (i j : Fin n) :
    matrixOfOnes S i j = 0 ∨ matrixOfOnes S i j = 1 := by
  unfold matrixOfOnes
  split <;> simp

theorem matrixOfOnes_transpose {n : ℕ} {S : Finset (Fin n × Fin n)} (h : Symm S) :
    (matrixOfOnes S)ᵀ = matrixOfOnes S := by
  ext i j
  change (if (j,i) ∈ S then (1 : ℤ) else 0) = if (i,j) ∈ S then 1 else 0
  simp [h j i]

theorem matrixOfOnes_row {n : ℕ} (S : Finset (Fin n × Fin n)) (i : Fin n) :
    (∑ j : Fin n, matrixOfOnes S i j) = ((rowSupport S i).card : ℤ) := by
  classical
  simp [matrixOfOnes, rowSupport]

theorem matrixOfOnes_intersection {n : ℕ} (S : Finset (Fin n × Fin n)) (i i' : Fin n) :
    (matrixOfOnes S * (matrixOfOnes S)ᵀ) i i' =
      (((rowSupport S i) ∩ (rowSupport S i')).card : ℤ) := by
  classical
  have eq (j : Fin n) :
       matrixOfOnes S i j * matrixOfOnes S i' j =
       if j ∈ (rowSupport S i) ∩ (rowSupport S i') then (1 : ℤ) else 0 := by
    by_cases hi : (i,j) ∈ S <;> by_cases hi' : (i',j) ∈ S <;>
      simp [matrixOfOnes, hi, hi']
  simp [Matrix.mul_apply, eq]
  congr 1
  ext j
  simp

end A352801Disproof


end

section
/- Component BoolAdapter.lean -/
namespace A352801Disproof
open OMA.S_oeis_a352801 Matrix
open scoped BigOperators

def boolOfOnes {n : ℕ} (S : Finset (Fin n × Fin n)) (i j : Fin n) : Bool :=
  decide ((i,j) ∈ S)

@[simp] theorem boolOfOnes_true {n : ℕ} {S : Finset (Fin n × Fin n)} {i j : Fin n} :
    boolOfOnes S i j = true ↔ (i,j) ∈ S := by simp [boolOfOnes]

theorem boolOfOnes_free {n : ℕ} {S : Finset (Fin n × Fin n)} (h : RectFree S) :
    RowPeel.Free (boolOfOnes S) := by
  intro i i' j j' hi hj
  simpa only [boolOfOnes_true] using h i i' j j' hi hj

theorem boolOfOnes_symm {n : ℕ} {S : Finset (Fin n × Fin n)} (h : Symm S) :
    ∀ i j, boolOfOnes S i j = boolOfOnes S j i := by
  intro i j
  simp [boolOfOnes,h i j]

theorem boolOfOnes_support {n : ℕ} (S : Finset (Fin n × Fin n)) (i : Fin n) :
    Finset.univ.filter (fun j => boolOfOnes S i j) = rowSupport S i := by
  ext j
  simp [rowSupport]

theorem row_of_ones {n : ℕ} (S : Finset (Fin n × Fin n)) (i : Fin n) :
    RowPeel.row Finset.univ (boolOfOnes S) i = (rowSupport S i).card := by
  simp only [RowPeel.row, boolOfOnes_support]

theorem count_boolOfOnes {n : ℕ} (S : Finset (Fin n × Fin n)) :
    ∑ i : Fin n, RowPeel.row Finset.univ (boolOfOnes S) i = S.card := by
  simp only [row_of_ones]
  exact (card_eq_rowSum S).symm

theorem matrixOfOnes_sum_filter {n : ℕ} (S : Finset (Fin n × Fin n))
    (p : Fin n → Prop) [DecidablePred p] (a : Fin n) :
    (∑ b : Fin n, if p b then matrixOfOnes S a b else 0) =
      (RowPeel.row (Finset.univ.filter p) (boolOfOnes S) a : ℤ) := by
  classical
  have e (b : Fin n) :
      (if p b then matrixOfOnes S a b else 0) =
      (if p b ∧ (a,b) ∈ S then (1 : ℤ) else 0) := by
    by_cases hp : p b <;> simp [hp,matrixOfOnes]
  simp only [e, RowPeel.row, Finset.filter_filter, boolOfOnes_true]
  simp [and_comm]

end A352801Disproof


end

section
/- Component Completion.lean -/
open Matrix
open scoped BigOperators
namespace A352801Completion

variable {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]

def allOnesZ (r c : Type*) : Matrix r c ℤ := fun _ _ => 1

theorem J_transpose (r c : Type*) : (allOnesZ r c)ᵀ = allOnesZ c r := rfl

theorem diag_q_apply {γ : Type*} [DecidableEq γ] (q : ℤ) (a b : γ) :
    (q • (1 : Matrix γ γ ℤ)) a b = if a = b then q else 0 := by
  rw [Matrix.smul_apply, Matrix.one_apply]
  split <;> simp

def completed (A : Matrix α α ℤ) (X : Matrix α β ℤ) (C : Matrix β β ℤ) :
    Matrix (α ⊕ β) (α ⊕ β) ℤ := Matrix.fromBlocks A X Xᵀ C

/-- A missing bottom-right block is forced by symmetry, constant degrees and the
independence of the indicator columns. No prior bottom-right count is needed. -/
theorem complete_of_counts (A : Matrix α α ℤ) (X : Matrix α β ℤ)
    (C : Matrix β β ℤ) (q : ℤ) (hA : A.IsSymm) (hC : C.IsSymm)
    (hrows : ∀ i, ∑ j, completed A X C i j = q+1)
    (hAA : A*A + X*Xᵀ = allOnesZ α α + q • (1 : Matrix α α ℤ))
    (hAX : A*X + X*C = allOnesZ α β)
    (hX : ∀ i : β, ∃ a : α, ∀ j, X a j = if j = i then 1 else 0) :
    completed A X C * completed A X C =
      allOnesZ (α ⊕ β) (α ⊕ β) + q • (1 : Matrix (α ⊕ β) (α ⊕ β) ℤ) := by
  let M := completed A X C
  let Q := M*M - (allOnesZ (α ⊕ β) (α ⊕ β) + q • (1 : Matrix (α ⊕ β) (α ⊕ β) ℤ))
  have hsM : M.IsSymm := hA.fromBlocks rfl hC
  have hsym (i j : α ⊕ β) : M i j = M j i := by
    exact congrFun (congrFun hsM j) i
  have hsQ : Q.IsSymm := by
    change Qᵀ = Q
    have hh : Mᵀ = M := hsM
    simp only [Q, Matrix.transpose_sub, Matrix.transpose_mul, Matrix.transpose_add,
      Matrix.transpose_smul, Matrix.transpose_one, J_transpose, hh] 
  have h11 (a b : α) : Q (Sum.inl a) (Sum.inl b) = 0 := by
    have h := congrFun (congrFun hAA a) b
    simpa only [Q, M, completed, Matrix.fromBlocks_multiply, Matrix.fromBlocks_apply₁₁,
      Matrix.fromBlocks_apply₁₂, Matrix.sub_apply, Matrix.add_apply, allOnesZ, diag_q_apply,
      Sum.inl.injEq] using sub_eq_zero.mpr h
  have h12 (a : α) (b : β) : Q (Sum.inl a) (Sum.inr b) = 0 := by
    have h := congrFun (congrFun hAX a) b
    have hab : (Sum.inl a : α ⊕ β) ≠ Sum.inr b := by simp
    simpa only [Q, M, completed, Matrix.fromBlocks_multiply, Matrix.fromBlocks_apply₁₁,
      Matrix.fromBlocks_apply₁₂, Matrix.sub_apply, Matrix.add_apply, allOnesZ, diag_q_apply,
      if_neg hab, add_zero] using sub_eq_zero.mpr h
  let R : Matrix β β ℤ := fun a b => Q (Sum.inr a) (Sum.inr b)
  have hQ : Q = Matrix.fromBlocks 0 0 0 R := by
    ext a b
    cases a with
    | inl a =>
      cases b with
      | inl b => simpa using h11 a b
      | inr b => simpa using h12 a b
    | inr a =>
      cases b with
      | inl b =>
        simpa using (congrFun (congrFun hsQ (Sum.inl b)) (Sum.inr a)).trans (h12 b a)
      | inr b => rfl
  have hMJ : M * allOnesZ (α ⊕ β) (α ⊕ β) = allOnesZ (α ⊕ β) (α ⊕ β) * M := by
    ext a b
    simp only [Matrix.mul_apply, allOnesZ, mul_one, one_mul]
    simp_rw [hsym _ b]
    exact (hrows a).trans (hrows b).symm
  have hcomm : M*Q = Q*M := by
    dsimp only [Q]
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_add, Matrix.add_mul,
      Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Matrix.one_mul, hMJ, Matrix.mul_assoc]
  have hXR : X*R = 0 := by
    rw [hQ] at hcomm
    have h := congrArg Matrix.toBlocks₁₂ hcomm
    simpa [M, completed, Matrix.fromBlocks_multiply] using h
  have hR : R = 0 := by
    ext i j
    obtain ⟨a,ha⟩ := hX i
    have h := congrFun (congrFun hXR a) j
    simpa [Matrix.mul_apply, ha, ite_mul] using h
  have hz : Q = 0 := by rw [hQ, hR, Matrix.fromBlocks_zero]
  exact sub_eq_zero.mp hz

/-- Class indicator, with a zero row on a vertex outside all classes. -/
def indicator (cls : α → Option β) : Matrix α β ℤ := fun a j =>
  match cls a with
  | none => 0
  | some i => if j = i then 1 else 0

theorem indicator_intersection (cls : α → Option β) (a b : α) :
    (indicator cls * (indicator cls)ᵀ) a b =
      if ∃ j, cls a = some j ∧ cls b = some j then 1 else 0 := by
  classical
  cases ha : cls a with
  | none => simp [indicator, Matrix.mul_apply, ha]
  | some i =>
    cases hb : cls b with
    | none => simp [indicator, Matrix.mul_apply, ha, hb]
    | some j =>
      by_cases h : i = j
      · subst j
        simp [indicator, Matrix.mul_apply, ha, hb, ite_mul]
      · simp [indicator, Matrix.mul_apply, ha, hb, ite_mul, h]

theorem indicator_mul_apply (cls : α → Option β) (C : Matrix β β ℤ) (a : α) (j : β) :
    (indicator cls * C) a j =
      match cls a with | none => 0 | some i => C i j := by
  classical
  cases ha : cls a <;> simp [indicator, Matrix.mul_apply, ha, ite_mul]

theorem indicator_sum (cls : α → Option β) (a : α) :
    (∑ j, indicator cls a j) = if cls a = none then 0 else 1 := by
  classical
  cases ha : cls a <;> simp [indicator, ha]

def completion7 (A : Matrix α α ℤ) (cls : α → Option (Fin 7))
    (K : Matrix (Fin 7) (Fin 7) ℤ) : Matrix (α ⊕ Fin 7) (α ⊕ Fin 7) ℤ :=
  completed A (indicator cls) (allOnesZ _ _ - K)

theorem completion7_correct (A : Matrix α α ℤ) (cls : α → Option (Fin 7))
    (K : Matrix (Fin 7) (Fin 7) ℤ) (q : ℤ)
    (hA : A.IsSymm) (hK : K.IsSymm)
    (hbitA : ∀ a b, A a b = 0 ∨ A a b = 1)
    (hbitK : ∀ i j, K i j = 0 ∨ K i j = 1)
    (hrowsA : ∀ a, ∑ b, A a b = q + (if cls a = none then 1 else 0))
    (hrowsK : ∀ i, ∑ j, K i j = 4)
    (hcount : ∀ i, ∑ a, indicator cls a i = q-2)
    (hne : ∀ i, ∃ a, cls a = some i)
    (ho : ∀ a b, a ≠ b →
      (A*A) a b = if ∃ j, cls a = some j ∧ cls b = some j then 0 else 1)
    (hx : ∀ a j, (A * indicator cls) a j =
      match cls a with | none => 1 | some i => K i j) :
    (completion7 A cls K).IsSymm ∧
    (∀ a b, completion7 A cls K a b = 0 ∨ completion7 A cls K a b = 1) ∧
    (∀ a, ∑ b, completion7 A cls K a b = q+1) ∧
    completion7 A cls K * completion7 A cls K =
      allOnesZ (α ⊕ Fin 7) (α ⊕ Fin 7) + q • (1 : Matrix (α ⊕ Fin 7) (α ⊕ Fin 7) ℤ) := by
  classical
  let X := indicator cls
  let C : Matrix (Fin 7) (Fin 7) ℤ := allOnesZ _ _ - K
  have hsC : C.IsSymm := by
    change Cᵀ = C
    have hh : Kᵀ = K := hK
    simp only [C, Matrix.transpose_sub, J_transpose, hh] 
  have hs : (completion7 A cls K).IsSymm := hA.fromBlocks rfl hsC
  have hbits (a b : α ⊕ Fin 7) :
      completion7 A cls K a b = 0 ∨ completion7 A cls K a b = 1 := by
    cases a with
    | inl a =>
      cases b with
      | inl b => exact hbitA a b
      | inr b => cases h : cls a <;> simp [completion7, completed, indicator, h] <;> tauto
    | inr a =>
      cases b with
      | inl b => cases h : cls b <;> simp [completion7, completed, indicator, h] <;> tauto
      | inr b => rcases hbitK a b with h | h <;> simp [completion7, completed, allOnesZ, h]
  have hr (a : α ⊕ Fin 7) : ∑ b, completion7 A cls K a b = q+1 := by
    cases a with
    | inl a =>
      rw [Fintype.sum_sum_type]
      change (∑ b, A a b) + (∑ j, indicator cls a j) = _
      rw [hrowsA, indicator_sum]
      split <;> ring
    | inr a =>
      rw [Fintype.sum_sum_type]
      change (∑ b, indicator cls b a) + (∑ j, (1-K a j)) = _
      rw [hcount, Finset.sum_sub_distrib, hrowsK]
      simpa using (show q-2+(7-4 : ℤ) = q+1 by ring)
  have hc11 : A*A + X*Xᵀ = allOnesZ α α + q • (1 : Matrix α α ℤ) := by
    ext a b
    change (A*A) a b + (indicator cls * (indicator cls)ᵀ) a b =
      (allOnesZ α α + q • (1 : Matrix α α ℤ)) a b
    rw [indicator_intersection]
    by_cases hab : a = b
    · subst b
      have hAaa : (A*A) a a = ∑ b, A a b := by
        rw [Matrix.mul_apply]
        apply Finset.sum_congr rfl
        intro b _
        have hb : A b a = A a b := congrFun (congrFun hA a) b
        rw [hb]
        rcases hbitA a b with h | h <;> simp [h]
      rw [hAaa, hrowsA]
      rw [Matrix.add_apply, diag_q_apply]
      cases h : cls a <;> simp [h, allOnesZ] <;> ring
    · rw [ho a b hab]
      simp only [Matrix.add_apply, allOnesZ, diag_q_apply, if_neg hab, add_zero]
      split <;> simp
  have hc12 : A*X + X*C = allOnesZ α (Fin 7) := by
    ext a j
    change (A*indicator cls) a j + (indicator cls * C) a j = 1
    rw [hx, indicator_mul_apply]
    cases h : cls a <;> simp [C, allOnesZ, h] <;> ring
  have hsupp (i : Fin 7) : ∃ a, ∀ j, X a j = if j = i then 1 else 0 := by
    obtain ⟨a,ha⟩ := hne i
    refine ⟨a, fun j => ?_⟩
    simp [X, indicator, ha]
  exact ⟨hs, hbits, hr, complete_of_counts A X C q hA hsC hr hc11 hc12 hsupp⟩

end A352801Completion


end

section
/- Component Cliques.lean -/
open Finset
open scoped BigOperators
namespace A352801Cliques
variable {L H : Type*} [DecidableEq L] [DecidableEq H]

/-- Closed missing-pair neighbourhood on the low vertices. -/
def closedMissing [Fintype L] (B : L → Finset L) (C : L → Finset H) (x : L) : Finset L :=
  Finset.univ.filter fun y => y = x ∨ (Disjoint (B x) (B y) ∧ Disjoint (C x) (C y))

@[simp] theorem mem_closedMissing [Fintype L] (B : L → Finset L) (C : L → Finset H) (x y : L) :
    y ∈ closedMissing B C x ↔ y = x ∨ (Disjoint (B x) (B y) ∧ Disjoint (C x) (C y)) := by
  simp [closedMissing]

/-- The possible common-low-neighbour obstructions to belonging to Sy account for at most 12
elements of Sx, since its columns partition the high rows and y belongs to Sx. -/
theorem smallDiff (B : L → Finset L) (C : L → Finset H) (S : L → Finset L)
    (hS : ∀ x y, y ∈ S x ↔ y = x ∨ (Disjoint (B x) (B y) ∧ Disjoint (C x) (C y)))
    (hBS : ∀ x y, y ∈ B x ↔ x ∈ B y) (hB : ∀ x, (B x).card = 4)
    (hCpack : ∀ x y z, y ∈ S x → z ∈ S x → y ≠ z → Disjoint (C y) (C z))
    {x y : L} (hy : y ∈ S x) : ((S x) \ (S y)).card ≤ 12 := by
  classical
  let U := (B y).biUnion fun h => (B h).erase y
  have hsub : (S x \ S y) ⊆ U := by
    intro w hw
    obtain ⟨hx, hnot⟩ := mem_sdiff.mp hw
    have hwy : w ≠ y := by
      intro he
      apply hnot
      exact (hS y w).2 (Or.inl he)
    have hd := hCpack x y w hy hx hwy.symm
    have hnd : ¬ Disjoint (B y) (B w) := by
      intro hd'
      exact hnot ((hS y w).2 (Or.inr ⟨hd',hd⟩))
    rw [Finset.disjoint_left] at hnd
    push Not at hnd
    obtain ⟨h, hhy, hhw⟩ := hnd
    exact mem_biUnion.mpr ⟨h,hhy,mem_erase.mpr ⟨hwy,(hBS w h).1 hhw⟩⟩
  refine (card_le_card hsub).trans ?_
  calc
    U.card ≤ ∑ h ∈ B y, ((B h).erase y).card := card_biUnion_le
    _ = ∑ h ∈ B y, (3 : ℕ) := by
      apply Finset.sum_congr rfl
      intro h hh
      rw [card_erase_of_mem ((hBS y h).1 hh), hB]
    _ = 12 := by simp [hB]

/-- Pure finite-incidence statement giving the seven clique fibres on instantiation at q=125. -/
theorem closed_eq (B : L → Finset L) (C : L → Finset H) (S : L → Finset L)
    (hS : ∀ x y, y ∈ S x ↔ y = x ∨ (Disjoint (B x) (B y) ∧ Disjoint (C x) (C y)))
    (hBS : ∀ x y, y ∈ B x ↔ x ∈ B y) (hB : ∀ x, (B x).card = 4)
    (hCpack : ∀ x y z, y ∈ S x → z ∈ S x → y ≠ z → Disjoint (C y) (C z))
    (hCover : ∀ x h, ∃ y ∈ S x, h ∈ C y)
    (hRect : ∀ v w, v ≠ w → (C v ∩ C w).card ≤ 1)
    (hlong : ∀ z, 12 < (C z).card)
    {s : ℕ} (hSize : ∀ x, (S x).card = s) {x y : L} (hy : y ∈ S x) :
      S y = S x := by
  classical
  by_contra hne
  have hz : ∃ z ∈ S y, z ∉ S x := by
    by_contra! h
    exact hne (eq_of_subset_of_card_le h (by rw [hSize,hSize]))
  obtain ⟨z, hzy, hzx⟩ := hz
  let U := (S x \ S y).biUnion fun w => C z ∩ C w
  have hsub : C z ⊆ U := by
    intro j hj
    obtain ⟨w, hw, hjw⟩ := hCover x j
    have hzw : z ≠ w := by
      rintro rfl
      exact hzx hw
    have hw' : w ∉ S y := by
      intro hwy
      exact (Finset.disjoint_left.mp (hCpack y z w hzy hwy hzw)) hj hjw
    exact mem_biUnion.mpr ⟨w,mem_sdiff.mpr ⟨hw,hw'⟩,mem_inter.mpr ⟨hj,hjw⟩⟩
  have hbnd : U.card ≤ 12 := by
    calc
      U.card ≤ ∑ w ∈ S x \ S y, (C z ∩ C w).card := card_biUnion_le
      _ ≤ ∑ w ∈ S x \ S y, (1 : ℕ) := by
        apply Finset.sum_le_sum
        intro w hw
        exact hRect z w (by
          rintro rfl
          exact hzx (mem_sdiff.mp hw).1)
      _ ≤ 12 := by
        simpa using smallDiff B C S hS hBS hB hCpack hy
  exact (not_le_of_gt (hlong z)) ((card_le_card hsub).trans hbnd)

/-- The row-sum equality for C(S incidence) logically gives both the disjointness and
coverage used above. The name "cover" refers to high vertices. -/
theorem exact_covers (C : L → Finset H) (S : L → Finset L)
    (hSum : ∀ x h, (∑ z ∈ S x, (if h ∈ C z then 1 else 0 : ℕ)) = 1) :
    (∀ x y z, y ∈ S x → z ∈ S x → y ≠ z → Disjoint (C y) (C z)) ∧
      (∀ x h, ∃ y ∈ S x, h ∈ C y) := by
  classical
  have h1 (x : L) (h : H) : ∃ z, (S x).filter (fun z => h ∈ C z) = {z} := by
    apply Finset.card_eq_one.mp
    rw [card_eq_sum_ones, sum_filter]
    exact hSum x h
  constructor
  · intro x y z hy hz hyz
    refine Finset.disjoint_left.mpr ?_
    intro h hY hZ
    obtain ⟨w, hw⟩ := h1 x h
    have hy' : y ∈ (S x).filter (fun z => h ∈ C z) := mem_filter.mpr ⟨hy,hY⟩
    have hz' : z ∈ (S x).filter (fun z => h ∈ C z) := mem_filter.mpr ⟨hz,hZ⟩
    rw [hw] at hy' hz'
    exact hyz ((mem_singleton.mp hy').trans (mem_singleton.mp hz').symm)
  · intro x h
    obtain ⟨w, hw⟩ := h1 x h
    have hmem : w ∈ (S x).filter (fun z => h ∈ C z) := by rw [hw]; simp
    have hm := mem_filter.mp hmem
    exact ⟨w,hm.1,hm.2⟩

theorem exact_covers_int (C : L → Finset H) (S : L → Finset L)
    (hSum : ∀ x h, (∑ z ∈ S x, (if h ∈ C z then 1 else 0 : ℤ)) = 1) :
    (∀ x y z, y ∈ S x → z ∈ S x → y ≠ z → Disjoint (C y) (C z)) ∧
      (∀ x h, ∃ y ∈ S x, h ∈ C y) := by
  apply exact_covers C S
  intro x h
  apply Int.ofNat_injective
  change (Nat.castRingHom ℤ) (∑ z ∈ S x, (if h ∈ C z then 1 else 0 : ℕ)) = 1
  rw [map_sum]
  have he (z : L) : (Nat.castRingHom ℤ) (if h ∈ C z then 1 else 0 : ℕ) =
      (if h ∈ C z then 1 else 0 : ℤ) := by
    split <;> simp
  simp_rw [he]
  exact hSum x h

variable [Fintype L]

/-- Adapter for the exact matrix product C(M+I)=allOnesZ. The left matrix has the high support columns,
and the right matrix is the indicator of closed missing-pair neighbourhoods. -/
theorem covers_of_matrix (C : L → Finset H) (S : L → Finset L)
    (hprod : Matrix.of (fun (i : H) (j : L) => if i ∈ C j then (1 : ℕ) else 0) *
            Matrix.of (fun (i : L) (j : L) => if i ∈ S j then (1 : ℕ) else 0) =
            Matrix.of (fun (_ : H) (_ : L) => (1 : ℕ))) :
    (∀ x y z, y ∈ S x → z ∈ S x → y ≠ z → Disjoint (C y) (C z)) ∧
      (∀ x h, ∃ y ∈ S x, h ∈ C y) := by
  apply exact_covers C S
  intro x h
  have he := congrFun (congrFun hprod h) x
  simp only [Matrix.mul_apply, Matrix.of_apply] at he
  have hfilter : Finset.univ.filter (fun z => z ∈ S x) = S x := by
    ext z
    simp
  rw [← hfilter, Finset.sum_filter]
  convert he using 1
  apply Finset.sum_congr rfl
  intro z _
  by_cases hs : z ∈ S x <;> simp [hs]

/-- Once nearby centres define the same cluster, the range of the cluster map is a partition. -/
theorem cluster_partition (S : L → Finset L)
    (hSelf : ∀ x, x ∈ S x) (hEq : ∀ x y, y ∈ S x → S y = S x) :
    ((Finset.univ.image S : Finset (Finset L)) : Set (Finset L)).PairwiseDisjoint id ∧
      (Finset.univ.image S : Finset (Finset L)).biUnion id = Finset.univ := by
  classical
  constructor
  · intro A hA B hB hAB
    obtain ⟨x,_,rfl⟩ := mem_image.mp hA
    obtain ⟨y,_,rfl⟩ := mem_image.mp hB
    refine Finset.disjoint_left.mpr ?_
    intro z hzx hzy
    exact hAB ((hEq x z hzx).symm.trans (hEq y z hzy))
  · apply eq_univ_of_forall
    intro x
    exact mem_biUnion.mpr ⟨S x,mem_image.mpr ⟨x,mem_univ _,rfl⟩,hSelf x⟩

theorem cluster_count (S : L → Finset L) (s : ℕ)
    (hSelf : ∀ x, x ∈ S x) (hEq : ∀ x y, y ∈ S x → S y = S x)
    (hSize : ∀ x, (S x).card = s) :
    (Finset.univ.image S : Finset (Finset L)).card * s = Fintype.card L := by
  classical
  obtain ⟨hDisj,hUniv⟩ := cluster_partition S hSelf hEq
  have h := card_biUnion hDisj
  rw [hUniv, card_univ] at h
  simpa only [show (∑ t ∈ (Finset.univ.image S : Finset (Finset L)), (id t).card) =
      ∑ t ∈ (Finset.univ.image S : Finset (Finset L)), s from Finset.sum_congr rfl (by
        intro t ht
        obtain ⟨x,_,rfl⟩ := mem_image.mp ht
        exact hSize x), sum_const, Nat.nsmul_eq_mul] using h.symm

theorem count_seven (S : L → Finset L) (s : ℕ) (hs : 0 < s)
    (hSelf : ∀ x, x ∈ S x) (hEq : ∀ x y, y ∈ S x → S y = S x)
    (hSize : ∀ x, (S x).card = s) (hL : Fintype.card L = 7*s) :
    (Finset.univ.image S : Finset (Finset L)).card = 7 :=
  Nat.eq_of_mul_eq_mul_right hs ((cluster_count S s hSelf hEq hSize).trans hL)

/-- Concretely label the seven clusters, with every label represented. -/
theorem label_seven (S : L → Finset L) (s : ℕ) (hs : 0 < s)
    (hSelf : ∀ x, x ∈ S x) (hEq : ∀ x y, y ∈ S x → S y = S x)
    (hSize : ∀ x, (S x).card = s) (hL : Fintype.card L = 7*s) :
    ∃ cls : L → Fin 7, Function.Surjective cls ∧
      ∀ x y, cls x = cls y ↔ y ∈ S x := by
  classical
  let T : Finset (Finset L) := Finset.univ.image S
  let e : T ≃ Fin 7 := Finset.equivFinOfCardEq (count_seven S s hs hSelf hEq hSize hL)
  let cl : L → T := fun x => ⟨S x, mem_image.mpr ⟨x,mem_univ _,rfl⟩⟩
  have hCl : Function.Surjective cl := by
    intro t
    have ht := t.property
    change t.val ∈ univ.image S at ht
    obtain ⟨x,_,hx⟩ := mem_image.mp ht
    exact ⟨x,Subtype.ext hx⟩
  refine ⟨fun x => e (cl x), e.surjective.comp hCl, ?_⟩
  intro x y
  constructor
  · intro h
    have hc : cl x = cl y := e.injective h
    have he : S x = S y := congrArg Subtype.val hc
    rw [he]
    exact hSelf y
  · intro h
    have he : cl x = cl y := Subtype.ext (hEq x y h).symm
    exact congrArg e he

end A352801Cliques


end

section
/- Component AmbientBalance.lean -/
open Matrix
open A352801Completion
open scoped BigOperators
namespace A352801Cliques

variable {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]

/-- In the degree-rigid graph, the commutator of adjacency with the closed missing matrix
is the same as its commutator with the all-ones matrix. -/
theorem closed_commutator (A D : Matrix α α ℤ) (q : ℤ)
    (hSq : A*A = allOnesZ α α + q • (1 : Matrix α α ℤ) - D) :
    A*D-D*A = A*allOnesZ α α-allOnesZ α α*A := by
  have h := Matrix.mul_assoc A A A
  rw [hSq] at h
  simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_add, Matrix.add_mul,
    Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Matrix.one_mul] at h
  calc
    A*D-D*A = A*allOnesZ α α-allOnesZ α α*A +
      ((allOnesZ α α*A+q • A-D*A) - (A*allOnesZ α α+q • A-A*D)) := by abel
    _ = _ := by rw [h,sub_self,add_zero]

/-- Evaluated version of the commutator, valid before choosing class labels. -/
theorem closed_entry (A D : Matrix α α ℤ) (q : ℤ)
    (hA : A.IsSymm)
    (hSq : A*A = allOnesZ α α + q • (1 : Matrix α α ℤ) - D) (a b : α) :
    (A*D) a b - (D*A) a b = (∑ j, A a j) - (∑ j, A b j) := by
  have h := congrArg (fun (m : Matrix α α ℤ) => m a b) (closed_commutator A D q hSq)
  change (A*D) a b - (D*A) a b = (A * allOnesZ α α) a b - (allOnesZ α α * A) a b at h
  rw [h]
  simp only [Matrix.mul_apply, allOnesZ, mul_one, one_mul]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  exact congrFun (congrFun hA b) j

/-- Before finding the classes, every high row meets every closed missing neighbourhood once,
since high rows of D vanish and the two relevant row degrees differ by 1. -/
theorem high_before_label (A D : Matrix α α ℤ) (q : ℤ)
    (hA : A.IsSymm)
    (hSq : A*A = allOnesZ α α + q • (1 : Matrix α α ℤ) - D)
    (a b : α) (hZero : ∀ j, D a j = 0)
    (ha : (∑ j, A a j) = q+1) (hb : (∑ j, A b j) = q) :
    (A*D) a b = 1 := by
  have he := closed_entry A D q hA hSq a b
  have hz : (D*A) a b = 0 := by simp [Matrix.mul_apply,hZero]
  rw [hz, sub_zero, ha, hb] at he
  omega

theorem adj_closures_apply (A : Matrix α α ℤ) (cls : α → Option β)
    (a b : α) (j : β) (hb : cls b = some j) :
    (A*(indicator cls*(indicator cls)ᵀ)) a b = (A*indicator cls) a j := by
  rw [← Matrix.mul_assoc]
  simp [Matrix.mul_apply,indicator,hb,mul_ite]

theorem closures_adj_apply (A : Matrix α α ℤ) (cls : α → Option β)
    (hA : A.IsSymm) (a b : α) (i : β) (ha : cls a = some i) :
    ((indicator cls*(indicator cls)ᵀ)*A) a b = (A*indicator cls) b i := by
  let D := indicator cls*(indicator cls)ᵀ
  have hD : Dᵀ = D := by simp [D,Matrix.transpose_mul]
  have hT : (A*D)ᵀ = D*A := by rw [Matrix.transpose_mul,hD,hA]
  have hh := congrArg (fun (m : Matrix α α ℤ) => m a b) hT
  change (A*D) b a = (D*A) a b at hh
  rw [← hh]
  exact adj_closures_apply A cls b a i ha

/-- Low-low class counts agree across representatives. This is exactly the hbal of
A352801Completion.exists_class_matrix. -/
theorem balance_after_label (A : Matrix α α ℤ) (cls : α → Option β) (q : ℤ)
    (hA : A.IsSymm)
    (hSq : A*A = allOnesZ α α + q • (1 : Matrix α α ℤ) -
      indicator cls * (indicator cls)ᵀ)
    (hRows : ∀ a, ∑ j, A a j = q + (if cls a = none then 1 else 0)) :
    ∀ a b i j, cls a = some i → cls b = some j →
      (A * indicator cls) a j = (A * indicator cls) b i := by
  intro a b i j ha hb
  have he := closed_entry A _ q hA hSq a b
  rw [adj_closures_apply A cls a b j hb, closures_adj_apply A cls hA a b i ha] at he
  simp [hRows,ha,hb] at he
  omega

/-- The high-row portion of hX in completion7_correct, after choosing class labels. -/
theorem high_after_label (A : Matrix α α ℤ) (cls : α → Option β) (q : ℤ)
    (hA : A.IsSymm)
    (hSq : A*A = allOnesZ α α + q • (1 : Matrix α α ℤ) -
      indicator cls * (indicator cls)ᵀ)
    (hRows : ∀ a, ∑ j, A a j = q + (if cls a = none then 1 else 0))
    (hne : ∀ j, ∃ b, cls b = some j) :
    ∀ a, cls a = none → ∀ j, (A * indicator cls) a j = 1 := by
  intro a ha j
  obtain ⟨b,hb⟩ := hne j
  have haRow : (∑ t, A a t) = q+1 := by simp [hRows,ha]
  have hbRow : (∑ t, A b t) = q := by simp [hRows,hb]
  have hzero (k : α) : (indicator cls * (indicator cls)ᵀ) a k = 0 := by
    simp [Matrix.mul_apply, indicator,ha]
  have h := high_before_label A _ q hA hSq a b hzero haRow hbRow
  rwa [adj_closures_apply A cls a b j hb] at h

section Lift
variable (low : α → Prop) [DecidablePred low]

def liftLabels (lab : Subtype low → β) (x : α) : Option β :=
  if hx : low x then some (lab ⟨x,hx⟩) else none

@[simp] theorem liftLabels_on_low (lab : Subtype low → β) (x : Subtype low) :
    liftLabels low lab x.val = some (lab x) := by
  simp [liftLabels,x.property]

@[simp] theorem liftLabels_none (lab : Subtype low → β) (x : α) :
    liftLabels low lab x = none ↔ ¬ low x := by
  by_cases hx : low x <;> simp [liftLabels,hx]

theorem liftLabels_hit (lab : Subtype low → β) (h : Function.Surjective lab) :
    ∀ i, ∃ x, liftLabels low lab x = some i := by
  intro i
  obtain ⟨x,hx⟩ := h i
  exact ⟨x.val,(liftLabels_on_low low lab x).trans (congrArg some hx)⟩

theorem liftLabels_card (lab : Subtype low → β) (i : β) :
    ((Finset.univ.filter (fun x => liftLabels low lab x = some i)).card : ℤ) =
      ((Finset.univ.filter (fun x : Subtype low => lab x = i)).card : ℤ) := by
  classical
  have hh : (Finset.univ.filter (fun x : Subtype low => lab x = i)).map
    (Function.Embedding.subtype low) = Finset.univ.filter (fun x => liftLabels low lab x = some i) := by
    ext x
    constructor
    · intro h
      obtain ⟨u,hu,rfl⟩ := Finset.mem_map.mp h
      have hi := (Finset.mem_filter.mp hu).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(liftLabels_on_low low lab u).trans (congrArg some hi)⟩
    · intro h
      have he := (Finset.mem_filter.mp h).2
      have hx : low x := by
        by_contra hh
        simp [liftLabels,hh] at he
      have hi : lab ⟨x,hx⟩ = i := by simpa [liftLabels,hx] using he
      exact Finset.mem_map.mpr
        ⟨⟨x,hx⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩,rfl⟩
  rw [← hh, Finset.card_map]

theorem indicator_count_of_clusters (lab : Subtype low → β) (h : Function.Surjective lab)
    (S : Subtype low → Finset (Subtype low)) (s : ℕ)
    (hMem : ∀ x y, lab x = lab y ↔ y ∈ S x) (hSize : ∀ x, (S x).card = s) :
    ∀ i, (∑ a, indicator (liftLabels low lab) a i) = (s : ℤ) := by
  classical
  intro i
  obtain ⟨x,hx⟩ := h i
  have he : Finset.univ.filter (fun y : Subtype low => lab y = i) = S x := by
    ext y
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,← hMem]
    rw [hx,eq_comm]
  calc
    (∑ a, indicator (liftLabels low lab) a i) =
        ((Finset.univ.filter (fun a => liftLabels low lab a = some i)).card : ℤ) := by
      rw [Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro a _
      cases ha : liftLabels low lab a <;> simp [ha,indicator,eq_comm]
    _ = _ := by rw [liftLabels_card, he, hSize]
def embeddedCluster (S : Subtype low → Finset (Subtype low)) (x : α) : Finset α :=
  if hx : low x then (S ⟨x,hx⟩).map (Function.Embedding.subtype low) else ∅

def closedMatrix (S : Subtype low → Finset (Subtype low)) : Matrix α α ℤ :=
  Matrix.of (fun a b => if a ∈ embeddedCluster low S b then 1 else 0)

theorem mem_embeddedCluster (S : Subtype low → Finset (Subtype low)) (a b : α) :
    a ∈ embeddedCluster low S b ↔ ∃ (ha : low a) (hb : low b), (⟨a, ha⟩ : Subtype low) ∈ S ⟨b,hb⟩ := by
  by_cases hb : low b
  · rw [embeddedCluster,dif_pos hb]
    constructor
    · intro h
      obtain ⟨x,hx,rfl⟩ := Finset.mem_map.mp h
      exact ⟨x.property,hb,hx⟩
    · rintro ⟨ha,hb',h⟩
      exact Finset.mem_map.mpr ⟨⟨a,ha⟩,h,rfl⟩
  · simp [embeddedCluster,hb]

theorem closedMatrix_zero (S : Subtype low → Finset (Subtype low)) (a : α) (ha : ¬ low a) :
    ∀ b, closedMatrix low S a b = 0 := by
  intro b
  simp [closedMatrix,mem_embeddedCluster,ha]

theorem mul_closedMatrix (A : Matrix α α ℤ) (S : Subtype low → Finset (Subtype low))
    (a : α) (b : Subtype low) :
    (A * closedMatrix low S) a b.val = ∑ z ∈ S b, A a z.val := by
  classical
  simp only [Matrix.mul_apply,closedMatrix,Matrix.of_apply,mul_ite,mul_one,mul_zero]
  rw [← Finset.sum_filter]
  have ee : Finset.univ.filter (fun j => j ∈ embeddedCluster low S b.val) =
      (S b).map (Function.Embedding.subtype low) := by
    ext j
    simp [embeddedCluster,b.property]
  rw [ee,Finset.sum_map] <;> rfl

theorem closedMatrix_indicator (S : Subtype low → Finset (Subtype low)) (lab : Subtype low → β)
    (hMem : ∀ x y, lab x = lab y ↔ y ∈ S x) :
    closedMatrix low S = indicator (liftLabels low lab) * (indicator (liftLabels low lab))ᵀ := by
  classical
  ext a b
  rw [indicator_intersection]
  simp only [closedMatrix,Matrix.of_apply,mem_embeddedCluster,liftLabels]
  by_cases ha : low a <;> by_cases hb : low b <;> simp [ha,hb,← hMem,eq_comm]

end Lift

end A352801Cliques


end

section
/- Component Specific125.lean -/
open Finset Matrix
open A352801Completion
open scoped BigOperators
namespace A352801Cliques

variable {α : Type*} [Fintype α] [DecidableEq α]
variable (low : α → Prop) [DecidablePred low]

def lowSupp (A : Matrix α α ℤ) (a : Subtype low) : Finset (Subtype low) :=
  Finset.univ.filter (fun b => A a.val b.val = 1)

def highSupp (A : Matrix α α ℤ) (a : Subtype low) : Finset {a : α // ¬ low a} :=
  Finset.univ.filter (fun b => A b.val a.val = 1)

def missing125 (A : Matrix α α ℤ) (a : Subtype low) : Finset (Subtype low) :=
  closedMissing (lowSupp low A) (highSupp low A) a

theorem adj_sym {A : Matrix α α ℤ} (hA : A.IsSymm) (i j : α) : A i j = A j i :=
  congrArg (fun (M : Matrix α α ℤ) => M j i) hA

theorem bit_sum_card {γ : Type*} [Fintype γ] (f : γ → ℤ)
    (hBit : ∀ j, f j = 0 ∨ f j = 1) :
    (∑ j, f j) = ((univ.filter fun j => f j = 1).card : ℤ) := by
  classical
  rw [Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro j _
  rcases hBit j with h | h <;> simp [h]

theorem low_card_eq_sum (A : Matrix α α ℤ) (hBit : ∀ i j, A i j = 0 ∨ A i j = 1)
    (a : Subtype low) : ((lowSupp low A a).card : ℤ) = ∑ j : Subtype low, A a.val j.val :=
  (bit_sum_card (fun j : Subtype low => A a.val j.val) (fun j => hBit _ _)).symm

theorem high_card_eq_sum (A : Matrix α α ℤ) (hA : A.IsSymm)
    (hBit : ∀ i j, A i j = 0 ∨ A i j = 1) (a : Subtype low) :
    ((highSupp low A a).card : ℤ) = ∑ j : {x : α // ¬ low x}, A a.val j.val := by
  unfold highSupp
  simp_rw [adj_sym hA _ a.val]
  exact (bit_sum_card (fun j : {x : α // ¬ low x} => A a.val j.val) (fun j => hBit _ _)).symm

theorem high_card125 (A : Matrix α α ℤ) (hA : A.IsSymm)
    (hBit : ∀ i j, A i j = 0 ∨ A i j = 1)
    (hRow : ∀ a, ∑ b, A a b = 125 + (if low a then 0 else 1))
    (hB : ∀ a, (lowSupp low A a).card = 4) (a : Subtype low) :
    (highSupp low A a).card = 121 := by
  have hs := Fintype.sum_subtype_add_sum_subtype low (fun j => A a.val j)
  rw [← low_card_eq_sum low A hBit a, ← high_card_eq_sum low A hA hBit a,
    hB, hRow, if_pos a.property] at hs
  omega

theorem gram_le_one (A : Matrix α α ℤ)
    (hGram : A*A = allOnesZ α α + (125:ℤ) • (1:Matrix α α ℤ) - closedMatrix low (missing125 low A))
    {a b : α} (h : a ≠ b) : (A*A) a b ≤ 1 := by
  rw [hGram]
  simp only [Matrix.sub_apply, Matrix.add_apply, allOnesZ, diag_q_apply, if_neg h, add_zero,
    closedMatrix,Matrix.of_apply]
  split <;> omega

theorem high_rect125 (A : Matrix α α ℤ) (hA : A.IsSymm)
    (hBit : ∀ i j, A i j = 0 ∨ A i j = 1)
    (hGram : A*A = allOnesZ α α + (125:ℤ) • (1:Matrix α α ℤ) - closedMatrix low (missing125 low A))
    (a b : Subtype low) (hab : a ≠ b) : (highSupp low A a ∩ highSupp low A b).card ≤ 1 := by
  classical
  apply Finset.card_le_one.mpr
  intro x hx y hy
  by_contra hxy
  have hxy' : x.val ≠ y.val := fun hh => hxy (Subtype.ext hh)
  have hab' : a.val ≠ b.val := fun hh => hab (Subtype.ext hh)
  simp only [mem_inter,highSupp,mem_filter,mem_univ,true_and] at hx hy
  have sx : A a.val x.val * A x.val b.val = 1 := by
    rw [adj_sym hA _ x.val,hx.1,hx.2,mul_one]
  have sy : A a.val y.val * A y.val b.val = 1 := by
    rw [adj_sym hA _ y.val,hy.1,hy.2,mul_one]
  have hs : (∑ j ∈ ({x.val,y.val} : Finset α), A a.val j * A j b.val) = 2 := by
    rw [Finset.sum_pair hxy',sx,sy]
    norm_num
  have hLe : (∑ j ∈ ({x.val,y.val} : Finset α), A a.val j * A j b.val) ≤
      ∑ j : α, A a.val j * A j b.val :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (by
      intro j _ _
      rcases hBit a.val j with h | h <;> rcases hBit j b.val with h' | h' <;> simp [h,h'])
  rw [hs, ← Matrix.mul_apply] at hLe
  have hb := gram_le_one low A hGram hab'
  omega

theorem high_exact_sum125 (A : Matrix α α ℤ) (hA : A.IsSymm)
    (hBit : ∀ i j, A i j = 0 ∨ A i j = 1)
    (hGram : A*A = allOnesZ α α + (125:ℤ) • (1:Matrix α α ℤ) - closedMatrix low (missing125 low A))
    (hRows : ∀ a, ∑ b, A a b = 125 + (if low a then 0 else 1))
    (a : Subtype low) (b : {x : α // ¬low x}) :
    (∑ z ∈ missing125 low A a, (if b ∈ highSupp low A z then 1 else 0 : ℤ)) = 1 := by
  let D := closedMatrix low (missing125 low A)
  have hh := high_before_label A D 125 hA hGram b.val a.val
    (closedMatrix_zero low _ b.val b.property)
    (by simp [hRows,b.property]) (by simp [hRows,a.property])
  rw [mul_closedMatrix low] at hh
  convert hh using 1
  apply Finset.sum_congr rfl
  intro z _
  rcases hBit b.val z.val with h | h <;> simp [highSupp,h]

theorem closed_column_sum (S : Subtype low → Finset (Subtype low)) (a : Subtype low) :
    (∑ j, closedMatrix low S j a.val) = ((S a).card : ℤ) := by
  classical
  have hM : Finset.univ.filter (fun j => j ∈ embeddedCluster low S a.val) =
      (S a).map (Function.Embedding.subtype low) := by
    ext j
    simp [embeddedCluster,a.property]
  unfold closedMatrix
  simp only [Matrix.of_apply]
  conv_lhs => rw [← Finset.sum_filter]
  rw [hM,Finset.sum_map]
  simp

theorem missing_size125 (A : Matrix α α ℤ) (hA : A.IsSymm)
    (hBit : ∀ i j, A i j = 0 ∨ A i j = 1)
    (hGram : A*A = allOnesZ α α + (125:ℤ) • (1:Matrix α α ℤ) - closedMatrix low (missing125 low A))
    (hRows : ∀ a, ∑ b, A a b = 125 + (if low a then 0 else 1))
    (hB : ∀ a, (lowSupp low A a).card = 4)
    (hN : Fintype.card α = 15744) (a : Subtype low) :
    (missing125 low A a).card = 123 := by
  have hs2 : (A*A).IsSymm := by
    change (A*A)ᵀ = A*A
    rw [Matrix.transpose_mul,hA]
  have hL : ∑ b, (A*A) b a.val = (15746 : ℤ) := by
    simp_rw [adj_sym hs2 _ a.val]
    simp only [Matrix.mul_apply]
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum, hRows, mul_add]
    rw [Finset.sum_add_distrib, ← Finset.sum_mul, hRows, if_pos a.property]
    have hhZ : (∑ j, A a.val j * (if low j then 0 else 1 : ℤ)) = 121 := by
      rw [← Fintype.sum_subtype_add_sum_subtype low]
      simp only [Subtype.prop, if_pos, mul_zero, Finset.sum_const_zero, zero_add]
      have hv : (∑ j : {x : α // ¬ low x},
          A a.val j.val * (if low j.val then 0 else 1 : ℤ)) =
          ∑ j : {x : α // ¬ low x}, A a.val j.val := by
        apply Finset.sum_congr rfl
        intro j _
        simp [j.property]
      rw [hv,← high_card_eq_sum low A hA hBit a, high_card125 low A hA hBit hRows hB a]
      norm_num
    rw [hhZ]
    norm_num
  have hR : (∑ b, (A*A) b a.val) = 15869 - ((missing125 low A a).card : ℤ) := by
    rw [hGram]
    simp only [Matrix.sub_apply,Matrix.add_apply,Finset.sum_sub_distrib,Finset.sum_add_distrib]
    rw [closed_column_sum low]
    simp only [allOnesZ,diag_q_apply]
    simp [hN] <;> norm_num
  omega

theorem labels125 (A : Matrix α α ℤ) (hA : A.IsSymm)
    (hBit : ∀ i j, A i j = 0 ∨ A i j = 1)
    (hGram : A*A = allOnesZ α α + (125:ℤ) • (1:Matrix α α ℤ) - closedMatrix low (missing125 low A))
    (hRows : ∀ a, ∑ b, A a b = 125 + (if low a then 0 else 1))
    (hB : ∀ a, (lowSupp low A a).card = 4)
    (hN : Fintype.card α = 15744)
    (hLowN : Fintype.card (Subtype low) = 861) :
    ∃ cls : α → Option (Fin 7),
      (∀ a, cls a = none ↔ ¬ low a) ∧
      (∀ i, ∃ a, cls a = some i) ∧
      (∀ i, (∑ a, indicator cls a i) = 123) ∧
      A*A = allOnesZ α α + (125:ℤ) • (1:Matrix α α ℤ) - indicator cls * (indicator cls)ᵀ := by
  let B := lowSupp low A
  let C := highSupp low A
  let S := missing125 low A
  have hS (x y : Subtype low) : y ∈ S x ↔
      y = x ∨ (Disjoint (B x) (B y) ∧ Disjoint (C x) (C y)) :=
    mem_closedMissing B C x y
  have hSym (x y : Subtype low) : y ∈ B x ↔ x ∈ B y := by
    simp only [B,lowSupp,mem_filter,mem_univ,true_and]
    rw [adj_sym hA x.val y.val]
  have hSize := missing_size125 low A hA hBit hGram hRows hB hN
  obtain ⟨hPack,hCover⟩ := exact_covers_int C S (high_exact_sum125 low A hA hBit hGram hRows)
  have hEq (x y : Subtype low) (hy : y ∈ S x) : S y = S x :=
    closed_eq B C S hS hSym hB hPack hCover (high_rect125 low A hA hBit hGram)
      (fun z => by
        have hC := high_card125 low A hA hBit hRows hB z
        change 12 < (highSupp low A z).card
        omega) hSize hy
  have hSelf (x : Subtype low) : x ∈ S x := (hS x x).mpr (Or.inl rfl)
  obtain ⟨lab,hsurj,hm⟩ := label_seven S 123 (by decide) hSelf hEq hSize (by omega)
  let cls := liftLabels low lab
  refine ⟨cls,liftLabels_none low lab,liftLabels_hit low lab hsurj,
    indicator_count_of_clusters low lab hsurj S 123 hm hSize,?_⟩
  rw [← closedMatrix_indicator low S lab hm]
  exact hGram

end A352801Cliques


end

section
/- Component ClosedSupport.lean -/
open scoped BigOperators
namespace A352801Cliques

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- A zero Gram entry means that the rows have no common 1. -/
theorem gram_zero_iff_no_common (A : Matrix α α ℤ) (hA : A.IsSymm)
    (hBit : ∀ a b, A a b = 0 ∨ A a b = 1) (a b : α) :
    (A * A) a b = 0 ↔ ∀ x, ¬ (A b x = 1 ∧ A a x = 1) := by
  have hh (x : α) : 0 ≤ A a x * A x b := by
    rcases hBit a x with ha | ha <;> rcases hBit x b with hb | hb <;> simp [ha,hb]
  rw [Matrix.mul_apply, Finset.sum_eq_zero_iff_of_nonneg (fun x _ => hh x)]
  simp only [Finset.mem_univ, true_implies]
  apply forall_congr'
  intro x
  rw [adj_sym hA x b]
  rcases hBit a x with ha | ha <;> rcases hBit b x with hb | hb <;> simp [ha,hb]

private theorem disjoint_split_iff_no_common (low : α → Prop) [DecidablePred low]
    (A : Matrix α α ℤ) (hA : A.IsSymm) (a b : Subtype low) :
    (Disjoint (lowSupp low A b) (lowSupp low A a) ∧
      Disjoint (highSupp low A b) (highSupp low A a)) ↔
      ∀ x, ¬ (A b.val x = 1 ∧ A a.val x = 1) := by
  simp only [Finset.disjoint_left, lowSupp, highSupp,
    Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨hL,hH⟩ x ⟨hb,ha⟩
    by_cases hx : low x
    · exact hL (a := ⟨x,hx⟩) hb ha
    · exact hH (a := ⟨x,hx⟩) ((adj_sym hA x b.val).trans hb)
        ((adj_sym hA x a.val).trans ha)
  · intro h
    constructor
    · intro x hb ha
      exact h x.val ⟨hb,ha⟩
    · intro x hb ha
      exact h x.val ⟨(adj_sym hA b.val x.val).trans hb,
        (adj_sym hA a.val x.val).trans ha⟩

/-- Entrywise formula for the ambient closed-missing matrix, with no large-size specialization. -/
theorem closed_support_formula (low : α → Prop) [DecidablePred low]
    (A : Matrix α α ℤ) (hA : A.IsSymm)
    (hBit : ∀ a b, A a b = 0 ∨ A a b = 1) (a b : α) :
    closedMatrix low (missing125 low A) a b =
      if low a ∧ low b ∧ (a = b ∨ (A * A) a b = 0) then 1 else 0 := by
  have hMem : a ∈ embeddedCluster low (missing125 low A) b ↔
      low a ∧ low b ∧ (a = b ∨ (A * A) a b = 0) := by
    rw [mem_embeddedCluster]
    constructor
    · rintro ⟨ha,hb,hm⟩
      refine ⟨ha,hb,?_⟩
      change (⟨a,ha⟩ : Subtype low) ∈
        closedMissing (lowSupp low A) (highSupp low A) ⟨b,hb⟩ at hm
      rcases (mem_closedMissing _ _ _ _).1 hm with hh | hh
      · exact Or.inl (congrArg Subtype.val hh)
      · exact Or.inr ((gram_zero_iff_no_common A hA hBit a b).2
          ((disjoint_split_iff_no_common low A hA ⟨a,ha⟩ ⟨b,hb⟩).1 hh))
    · rintro ⟨ha,hb,hm⟩
      refine ⟨ha,hb,?_⟩
      change (⟨a,ha⟩ : Subtype low) ∈
        closedMissing (lowSupp low A) (highSupp low A) ⟨b,hb⟩
      apply (mem_closedMissing _ _ _ _).2
      rcases hm with hh | hh
      · exact Or.inl (Subtype.ext hh)
      · exact Or.inr ((disjoint_split_iff_no_common low A hA ⟨a,ha⟩ ⟨b,hb⟩).2
          ((gram_zero_iff_no_common A hA hBit a b).1 hh))
  simp only [closedMatrix, Matrix.of_apply, hMem]

end A352801Cliques


end

section
/- Component GramAdapter.lean -/
namespace A352801Disproof
open OMA.S_oeis_a352801 Matrix A352801Completion

theorem gram_of_overlap {n : ℕ} (q : ℕ) (S : Finset (Fin n × Fin n))
    (hs : Symm S) (hr : RectFree S) (low : Fin n → Prop) [DecidablePred low]
    (D : Matrix (Fin n) (Fin n) ℤ)
    (hdegree : ∀ i, (rowSupport S i).card = q + (if low i then 0 else 1))
    (hhigh : ∀ i j, i ≠ j → (¬ low i ∨ ¬ low j) →
      ((rowSupport S i) ∩ (rowSupport S j)).card = 1)
    (hD : ∀ i j, D i j =
      if low i ∧ low j ∧ (i = j ∨ ((rowSupport S i) ∩ (rowSupport S j)).card = 0)
      then 1 else 0) :
    matrixOfOnes S * matrixOfOnes S =
      allOnesZ (Fin n) (Fin n) + (q : ℤ) • (1 : Matrix (Fin n) (Fin n) ℤ) - D := by
  classical
  ext i j
  have hd : (matrixOfOnes S * matrixOfOnes S) i j =
      (((rowSupport S i) ∩ (rowSupport S j)).card : ℤ) := by
    simpa only [matrixOfOnes_transpose hs] using matrixOfOnes_intersection S i j
  rw [hd]
  rw [Matrix.sub_apply, Matrix.add_apply, diag_q_apply, hD]
  change (((rowSupport S i) ∩ (rowSupport S j)).card : ℤ) =
    1 + (if i=j then (q : ℤ) else 0) -
    (if low i ∧ low j ∧ (i=j ∨ ((rowSupport S i) ∩ (rowSupport S j)).card = 0) then 1 else 0)
  by_cases he : i = j
  · subst j
    by_cases hl : low i <;> simp [hl,hdegree,add_comm]
  · by_cases hli : low i
    · by_cases hlj : low j
      · have hl := support_rectFree_iff.1 hr i j he
        by_cases hzero : ((rowSupport S i) ∩ (rowSupport S j)).card = 0
        · simp [he,hli,hlj,hzero]
        · have h1 : ((rowSupport S i) ∩ (rowSupport S j)).card = 1 := by omega
          simp [he,hli,hlj,h1]
      · simp [he,hli,hlj,hhigh i j he (Or.inr hlj)]
    · simp [he,hli,hhigh i j he (Or.inl hli)]

theorem low_count_of_total {n : ℕ} (q t m : ℕ) (S : Finset (Fin n × Fin n))
    (hcard : S.card = t) (htotal : t+m = n*(q+1))
    (low : Fin n → Prop) [DecidablePred low]
    (hdegree : ∀ i, (rowSupport S i).card = q + (if low i then 0 else 1)) :
    (Finset.univ.filter low).card = m := by
  classical
  have hc := card_eq_rowSum S
  have hsum : (∑ _i : Fin n, q) = n*q := by
    calc
      (∑ _i : Fin n, q) = (Finset.univ : Finset (Fin n)).card * q :=
        Finset.sum_const_nat (fun _ _ => rfl)
      _ = n*q := by simp
  simp only [hdegree,Finset.sum_add_distrib] at hc
  rw [hsum,hcard] at hc
  have hN : (∑ x : Fin n, if low x then 0 else 1) = (Finset.univ.filter (fun i => ¬ low i)).card := by
    rw [Finset.card_eq_sum_ones, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro x _
    by_cases hi : low x <;> simp [hi]
  rw [hN] at hc
  have hs := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (Fin n))) low
  simp only [Finset.card_univ,Fintype.card_fin] at hs
  rw [Nat.mul_add, Nat.mul_one] at htotal
  omega

end A352801Disproof


end

section
/- Component SupportAdapters.lean -/
open Matrix Finset
open scoped BigOperators
namespace A352801Cliques
variable {α β : Type*} [Fintype α] [DecidableEq α]
variable (low : α → Prop) [DecidablePred low]

theorem lowSupp_filter_card (A : Matrix α α ℤ) (a : Subtype low) :
    (lowSupp low A a).card = (univ.filter (fun b => low b ∧ A a.val b = 1)).card := by
  have hm : (lowSupp low A a).map (Function.Embedding.subtype low) =
      univ.filter (fun b => low b ∧ A a.val b = 1) := by
    ext x
    constructor
    · intro h
      obtain ⟨x,hx,rfl⟩ := mem_map.mp h
      exact mem_filter.mpr ⟨mem_univ _,x.property,(mem_filter.mp hx).2⟩
    · intro h
      obtain ⟨_,hl,ha⟩ := mem_filter.mp h
      exact mem_map.mpr ⟨⟨x,hl⟩,mem_filter.mpr ⟨mem_univ _,ha⟩,rfl⟩
  rw [← hm, card_map]

theorem low_sum_by_option (A : Matrix α α ℤ) (cls : α → Option β)
    (hBit : ∀ i j, A i j = 0 ∨ A i j = 1)
    (hB : ∀ a, (lowSupp low A a).card = 4)
    (hL : ∀ a, cls a = none ↔ ¬low a) :
    ∀ a, cls a ≠ none → (∑ b, if cls b = none then 0 else A a b) = 4 := by
  classical
  intro a ha
  have hl : low a := by
    by_contra hn
    exact ha ((hL a).2 hn)
  rw [← Fintype.sum_subtype_add_sum_subtype low]
  have h1 :
      (∑ b : Subtype low, if cls b.val = none then 0 else A a b.val) =
        (∑ b : Subtype low, A a b.val) := by
    apply Finset.sum_congr rfl
    intro b _
    have he : cls b.val ≠ none := fun h => (hL _).1 h b.property
    rw [if_neg he]
  have h2 :
      (∑ b : {x : α // ¬low x}, if cls b.val = none then 0 else A a b.val) = 0 := by
    apply Finset.sum_eq_zero
    intro b _
    rw [if_pos ((hL _).2 b.property)]
  rw [h1,h2,add_zero,← low_card_eq_sum low A hBit ⟨a,hl⟩, hB] <;> rfl

end A352801Cliques


end

section
/- Component Specific27.lean -/
open Finset Matrix
open A352801Completion
open scoped BigOperators
namespace A352801Cliques

variable {α : Type*} [Fintype α] [DecidableEq α]
variable (low : α → Prop) [DecidablePred low]

abbrev missing27 (A : Matrix α α ℤ) := missing125 low A

theorem high_card27 (A : Matrix α α ℤ) (hA : A.IsSymm)
    (hBit : ∀ i j, A i j = 0 ∨ A i j = 1)
    (hRow : ∀ a, ∑ b, A a b = 27 + (if low a then 0 else 1))
    (hB : ∀ a, (lowSupp low A a).card = 4) (a : Subtype low) :
    (highSupp low A a).card = 23 := by
  have hs := Fintype.sum_subtype_add_sum_subtype low (fun j => A a.val j)
  rw [← low_card_eq_sum low A hBit a, ← high_card_eq_sum low A hA hBit a,
    hB, hRow, if_pos a.property] at hs
  omega

theorem gram_le_one27 (A : Matrix α α ℤ)
    (hGram : A*A = allOnesZ α α + (27:ℤ) • (1:Matrix α α ℤ) - closedMatrix low (missing27 low A))
    {a b : α} (h : a ≠ b) : (A*A) a b ≤ 1 := by
  rw [hGram]
  simp only [Matrix.sub_apply, Matrix.add_apply, allOnesZ, diag_q_apply, if_neg h, add_zero,
    closedMatrix,Matrix.of_apply]
  split <;> omega

theorem high_rect27 (A : Matrix α α ℤ) (hA : A.IsSymm)
    (hBit : ∀ i j, A i j = 0 ∨ A i j = 1)
    (hGram : A*A = allOnesZ α α + (27:ℤ) • (1:Matrix α α ℤ) - closedMatrix low (missing27 low A))
    (a b : Subtype low) (hab : a ≠ b) : (highSupp low A a ∩ highSupp low A b).card ≤ 1 := by
  classical
  apply Finset.card_le_one.mpr
  intro x hx y hy
  by_contra hxy
  have hxy' : x.val ≠ y.val := fun hh => hxy (Subtype.ext hh)
  have hab' : a.val ≠ b.val := fun hh => hab (Subtype.ext hh)
  simp only [mem_inter,highSupp,mem_filter,mem_univ,true_and] at hx hy
  have sx : A a.val x.val * A x.val b.val = 1 := by
    rw [adj_sym hA _ x.val,hx.1,hx.2,mul_one]
  have sy : A a.val y.val * A y.val b.val = 1 := by
    rw [adj_sym hA _ y.val,hy.1,hy.2,mul_one]
  have hs : (∑ j ∈ ({x.val,y.val} : Finset α), A a.val j * A j b.val) = 2 := by
    rw [Finset.sum_pair hxy',sx,sy]
    norm_num
  have hLe : (∑ j ∈ ({x.val,y.val} : Finset α), A a.val j * A j b.val) ≤
      ∑ j : α, A a.val j * A j b.val :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (by
      intro j _ _
      rcases hBit a.val j with h | h <;> rcases hBit j b.val with h' | h' <;> simp [h,h'])
  rw [hs, ← Matrix.mul_apply] at hLe
  have hb := gram_le_one27 low A hGram hab'
  omega

theorem high_exact_sum27 (A : Matrix α α ℤ) (hA : A.IsSymm)
    (hBit : ∀ i j, A i j = 0 ∨ A i j = 1)
    (hGram : A*A = allOnesZ α α + (27:ℤ) • (1:Matrix α α ℤ) - closedMatrix low (missing27 low A))
    (hRows : ∀ a, ∑ b, A a b = 27 + (if low a then 0 else 1))
    (a : Subtype low) (b : {x : α // ¬low x}) :
    (∑ z ∈ missing27 low A a, (if b ∈ highSupp low A z then 1 else 0 : ℤ)) = 1 := by
  let D := closedMatrix low (missing27 low A)
  have hh := high_before_label A D 27 hA hGram b.val a.val
    (closedMatrix_zero low _ b.val b.property)
    (by simp [hRows,b.property]) (by simp [hRows,a.property])
  rw [mul_closedMatrix low] at hh
  convert hh using 1
  apply Finset.sum_congr rfl
  intro z _
  rcases hBit b.val z.val with h | h <;> simp [highSupp,h]

theorem missing_size27 (A : Matrix α α ℤ) (hA : A.IsSymm)
    (hBit : ∀ i j, A i j = 0 ∨ A i j = 1)
    (hGram : A*A = allOnesZ α α + (27:ℤ) • (1:Matrix α α ℤ) - closedMatrix low (missing27 low A))
    (hRows : ∀ a, ∑ b, A a b = 27 + (if low a then 0 else 1))
    (hB : ∀ a, (lowSupp low A a).card = 4)
    (hN : Fintype.card α = 750) (a : Subtype low) :
    (missing27 low A a).card = 25 := by
  have hs2 : (A*A).IsSymm := by
    change (A*A)ᵀ = A*A
    rw [Matrix.transpose_mul,hA]
  have hL : ∑ b, (A*A) b a.val = (752 : ℤ) := by
    simp_rw [adj_sym hs2 _ a.val]
    simp only [Matrix.mul_apply]
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum, hRows, mul_add]
    rw [Finset.sum_add_distrib, ← Finset.sum_mul, hRows, if_pos a.property]
    have hhZ : (∑ j, A a.val j * (if low j then 0 else 1 : ℤ)) = 23 := by
      rw [← Fintype.sum_subtype_add_sum_subtype low]
      simp only [Subtype.prop, if_pos, mul_zero, Finset.sum_const_zero, zero_add]
      have hv : (∑ j : {x : α // ¬ low x},
          A a.val j.val * (if low j.val then 0 else 1 : ℤ)) =
          ∑ j : {x : α // ¬ low x}, A a.val j.val := by
        apply Finset.sum_congr rfl
        intro j _
        simp [j.property]
      rw [hv,← high_card_eq_sum low A hA hBit a, high_card27 low A hA hBit hRows hB a]
      norm_num
    rw [hhZ]
    norm_num
  have hR : (∑ b, (A*A) b a.val) = 777 - ((missing27 low A a).card : ℤ) := by
    rw [hGram]
    simp only [Matrix.sub_apply,Matrix.add_apply,Finset.sum_sub_distrib,Finset.sum_add_distrib]
    rw [closed_column_sum low]
    simp only [allOnesZ,diag_q_apply]
    simp [hN] <;> norm_num
  omega

theorem labels27 (A : Matrix α α ℤ) (hA : A.IsSymm)
    (hBit : ∀ i j, A i j = 0 ∨ A i j = 1)
    (hGram : A*A = allOnesZ α α + (27:ℤ) • (1:Matrix α α ℤ) - closedMatrix low (missing27 low A))
    (hRows : ∀ a, ∑ b, A a b = 27 + (if low a then 0 else 1))
    (hB : ∀ a, (lowSupp low A a).card = 4)
    (hN : Fintype.card α = 750)
    (hLowN : Fintype.card (Subtype low) = 175) :
    ∃ cls : α → Option (Fin 7),
      (∀ a, cls a = none ↔ ¬ low a) ∧
      (∀ i, ∃ a, cls a = some i) ∧
      (∀ i, (∑ a, indicator cls a i) = 25) ∧
      A*A = allOnesZ α α + (27:ℤ) • (1:Matrix α α ℤ) - indicator cls * (indicator cls)ᵀ := by
  let B := lowSupp low A
  let C := highSupp low A
  let S := missing27 low A
  have hS (x y : Subtype low) : y ∈ S x ↔
      y = x ∨ (Disjoint (B x) (B y) ∧ Disjoint (C x) (C y)) :=
    mem_closedMissing B C x y
  have hSym (x y : Subtype low) : y ∈ B x ↔ x ∈ B y := by
    simp only [B,lowSupp,mem_filter,mem_univ,true_and]
    rw [adj_sym hA x.val y.val]
  have hSize := missing_size27 low A hA hBit hGram hRows hB hN
  obtain ⟨hPack,hCover⟩ := exact_covers_int C S (high_exact_sum27 low A hA hBit hGram hRows)
  have hEq (x y : Subtype low) (hy : y ∈ S x) : S y = S x :=
    closed_eq B C S hS hSym hB hPack hCover (high_rect27 low A hA hBit hGram)
      (fun z => by
        have hC := high_card27 low A hA hBit hRows hB z
        change 12 < (highSupp low A z).card
        omega) hSize hy
  have hSelf (x : Subtype low) : x ∈ S x := (hS x x).mpr (Or.inl rfl)
  obtain ⟨lab,hsurj,hm⟩ := label_seven S 25 (by decide) hSelf hEq hSize (by omega)
  let cls := liftLabels low lab
  refine ⟨cls,liftLabels_none low lab,liftLabels_hit low lab hsurj,
    indicator_count_of_clusters low lab hsurj S 25 hm hSize,?_⟩
  rw [← closedMatrix_indicator low S lab hm]
  exact hGram

end A352801Cliques


end

section
/- Component CompletionBalance.lean -/
open Matrix
open scoped BigOperators
namespace A352801Completion
variable {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]

/-- For a common-neighbor-missing class there is at most one edge from any old vertex to it. -/
theorem class_count_bit (A : Matrix α α ℤ) (cls : α → Option β)
    (hA : A.IsSymm) (hbit : ∀ a b, A a b = 0 ∨ A a b = 1)
    (hmiss : ∀ b c i, b ≠ c → cls b = some i → cls c = some i →
      (A*A) b c = 0) (a : α) (i : β) :
    (A * indicator cls) a i = 0 ∨ (A * indicator cls) a i = 1 := by
  classical
  let f (b : α) := A a b * indicator cls b i
  have hf (b : α) : f b = 0 ∨ f b = 1 := by
    rcases hbit a b with h | h
    · simp [f,h]
    · cases hs : cls b <;> simp [f, indicator, hs, h] <;> tauto
  have fsupp (b : α) (hb : f b = 1) : A a b = 1 ∧ cls b = some i := by
    rcases hbit a b with h | h
    · simp [f,h] at hb
    · refine ⟨h,?_⟩
      cases hs : cls b with
      | none => simp [f,indicator,hs,h] at hb
      | some j =>
        by_cases hh : i=j
        · simp [hs,hh]
        · simp [f,indicator,hs,h,hh] at hb
  have hsub (b c : α) (hb : f b = 1) (hc : f c = 1) : b = c := by
    by_contra hne
    have h := hmiss b c i hne (fsupp b hb).2 (fsupp c hc).2
    have hs : A b a = A a b := congrFun (congrFun hA a) b
    have hp : A b a * A a c = 1 := by
      rw [hs,(fsupp b hb).1,(fsupp c hc).1]
      norm_num
    have f_le : A b a * A a c ≤ ∑ x, A b x * A x c :=
      Finset.single_le_sum (f := fun x : α => A b x * A x c) (fun x _ => by
        rcases hbit b x with hh | hh <;> rcases hbit x c with hh' | hh' <;> simp [hh,hh']) (Finset.mem_univ a)
    rw [← Matrix.mul_apply, h, hp] at f_le
    omega
  change (∑ b, f b) = 0 ∨ (∑ b, f b) = 1
  by_cases hh : ∃ b, f b = 1
  · right
    obtain ⟨b,hb⟩ := hh
    rw [Finset.sum_eq_single b]
    · exact hb
    · intro c _ hne
      rcases hf c with hc | hc
      · exact hc
      · exact (hne (hsub c b hc hb)).elim
    · simp
  · left
    apply Finset.sum_eq_zero
    intro b _
    rcases hf b with h | h
    · exact h
    · exact (hh ⟨b,h⟩).elim

theorem sum_class_counts (A : Matrix α α ℤ) (cls : α → Option β) (a : α) :
    (∑ j, (A * indicator cls) a j) =
      ∑ b, if cls b = none then 0 else A a b := by
  classical
  simp only [Matrix.mul_apply]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro b _
  rw [← Finset.mul_sum, indicator_sum]
  split <;> simp

/-- Balance across all representatives makes the class-to-class counts a single symmetric bit matrix. -/
theorem exists_class_matrix (A : Matrix α α ℤ) (cls : α → Option β)
    (hne : ∀ i, ∃ a, cls a = some i)
    (hbal : ∀ a b i j, cls a = some i → cls b = some j →
      (A * indicator cls) a j = (A * indicator cls) b i)
    (hbit : ∀ a i, (A * indicator cls) a i = 0 ∨ (A * indicator cls) a i = 1)
    (h4 : ∀ a, cls a ≠ none → (∑ b, if cls b = none then 0 else A a b) = 4) :
    ∃ K : Matrix β β ℤ, K.IsSymm ∧ (∀ i j, K i j = 0 ∨ K i j = 1) ∧
      (∀ i, ∑ j, K i j = 4) ∧
      (∀ a i j, cls a = some i → (A * indicator cls) a j = K i j) := by
  classical
  let chosen (i : β) := Classical.choose (hne i)
  have hchosen (i : β) : cls (chosen i) = some i := Classical.choose_spec (hne i)
  let K : Matrix β β ℤ := fun i j => (A * indicator cls) (chosen i) j
  refine ⟨K, ?_, ?_, ?_, ?_⟩
  · change Kᵀ = K
    ext i j
    exact hbal (chosen j) (chosen i) j i (hchosen j) (hchosen i)
  · intro i j
    exact hbit (chosen i) j
  · intro i
    change (∑ j, (A*indicator cls) (chosen i) j) = 4
    rw [sum_class_counts]
    apply h4
    simp [hchosen]
  · intro a i j ha
    exact (hbal a (chosen j) i j ha (hchosen j)).trans
      (hbal (chosen j) (chosen i) j i (hchosen j) (hchosen i))

end A352801Completion


end

section
/- Component CompletionFano.lean -/
open Matrix
open scoped BigOperators
namespace A352801Completion
variable {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]

theorem indicator_transpose_intersection (cls : α → Option β) (i j : β) :
    ((indicator cls)ᵀ * indicator cls) i j =
      if i = j then ∑ a, indicator cls a i else 0 := by
  classical
  rw [Matrix.mul_apply]
  by_cases hij : i = j
  · subst j
    rw [if_pos rfl]
    apply Finset.sum_congr rfl
    intro a _
    cases ha : cls a with
    | none => simp [indicator, ha]
    | some v => by_cases h : i=v <;> simp [indicator, ha, h]
  · rw [if_neg hij]
    apply Finset.sum_eq_zero
    intro a _
    cases ha : cls a with
    | none => simp [indicator, ha]
    | some v =>
      by_cases h : i=v
      · have hne : j ≠ v := by intro hj; exact hij (h.trans hj.symm)
        simp [indicator, ha, h, hne]
      · simp [indicator, ha, h]

theorem completion7_inner_fano (A : Matrix α α ℤ) (cls : α → Option (Fin 7))
    (K : Matrix (Fin 7) (Fin 7) ℤ) (q : ℤ)
    (hcount : ∀ i, ∑ a, indicator cls a i = q-2)
    (hrowsK : ∀ i, ∑ j, K i j = 4)
    [DecidableEq α]
    (hsq : completion7 A cls K * completion7 A cls K =
      allOnesZ (α ⊕ Fin 7) (α ⊕ Fin 7) + q • (1 : Matrix (α ⊕ Fin 7) (α ⊕ Fin 7) ℤ)) :
    (∀ i : Fin 7, ∑ j : Fin 7, (allOnesZ (Fin 7) (Fin 7) - K) i j = 3) ∧
    (allOnesZ (Fin 7) (Fin 7) - K) * (allOnesZ (Fin 7) (Fin 7) - K) = allOnesZ (Fin 7) (Fin 7) + (2 : ℤ) • (1 : Matrix (Fin 7) (Fin 7) ℤ) := by
  constructor
  · intro i
    change ∑ j : Fin 7, (1-K i j) = 3
    rw [Finset.sum_sub_distrib,hrowsK]
    norm_num
  · ext i j
    have hh := congrFun (congrFun hsq (Sum.inr i)) (Sum.inr j)
    simp only [completion7, completed, Matrix.fromBlocks_multiply, Matrix.fromBlocks_apply₂₂,
      Matrix.add_apply, allOnesZ, diag_q_apply, Sum.inr.injEq, indicator_transpose_intersection,
      hcount] at hh ⊢
    by_cases h : i=j
    · subst j
      simp only [if_true] at hh ⊢
      omega
    · simp only [if_neg h] at hh ⊢
      omega

end A352801Completion


end

section
/- Component CompletionReady.lean -/
open Matrix
open scoped BigOperators
namespace A352801Completion
variable {α : Type*} [Fintype α] [DecidableEq α]

/-- The complete ambient matrix and its induced new block, packaged together.
The balance input concerns pairs of vertices already labeled with their
nonempty missing-neighbor classes. -/
theorem completion7_from_balance (A : Matrix α α ℤ) (cls : α → Option (Fin 7))
    (q : ℤ) (hA : A.IsSymm) (hbitA : ∀ a b, A a b = 0 ∨ A a b = 1)
    (hrowsA : ∀ a, ∑ b, A a b = q + (if cls a = none then 1 else 0))
    (hcount : ∀ i, ∑ a, indicator cls a i = q-2)
    (hne : ∀ i, ∃ a, cls a = some i)
    (ho : ∀ a b, a ≠ b →
      (A*A) a b = if ∃ j, cls a = some j ∧ cls b = some j then 0 else 1)
    (hhigh : ∀ a i, cls a = none → (A * indicator cls) a i = 1)
    (hbal : ∀ a b i j, cls a = some i → cls b = some j →
      (A * indicator cls) a j = (A * indicator cls) b i)
    (h4 : ∀ a, cls a ≠ none → (∑ b, if cls b = none then 0 else A a b) = 4) :
    ∃ K : Matrix (Fin 7) (Fin 7) ℤ,
      let M := completion7 A cls K
      let F := allOnesZ (Fin 7) (Fin 7) - K
      M.IsSymm ∧ (∀ a b, M a b = 0 ∨ M a b = 1) ∧ (∀ a, ∑ b, M a b = q+1) ∧
      M*M = allOnesZ (α ⊕ Fin 7) (α ⊕ Fin 7) + q • (1 : Matrix (α ⊕ Fin 7) (α ⊕ Fin 7) ℤ) ∧
      F.IsSymm ∧ (∀ i j, F i j = 0 ∨ F i j = 1) ∧ (∀ i, ∑ j, F i j = 3) ∧
      F*F = allOnesZ (Fin 7) (Fin 7) + (2 : ℤ) • (1 : Matrix (Fin 7) (Fin 7) ℤ) := by
  classical
  have hmiss (b c : α) (i : Fin 7) (hne' : b ≠ c)
      (hb : cls b = some i) (hc : cls c = some i) : (A*A) b c = 0 := by
    rw [ho b c hne', if_pos ⟨i,hb,hc⟩]
  obtain ⟨K,hK,hkbit,hkrows,hklow⟩ := exists_class_matrix A cls hne hbal
    (class_count_bit A cls hA hbitA hmiss) h4
  have hx (a : α) (j : Fin 7) :
      (A * indicator cls) a j =
        match cls a with | none => 1 | some i => K i j := by
    cases h : cls a
    · exact hhigh a j h
    · exact hklow a _ j h
  obtain ⟨hms,hmb,hmr,hm2⟩ := completion7_correct A cls K q hA hK hbitA hkbit hrowsA
    hkrows hcount hne ho hx
  obtain ⟨hfr,hf2⟩ := completion7_inner_fano A cls K q hcount hkrows hm2
  have hfSym : (allOnesZ (Fin 7) (Fin 7) - K).IsSymm := by
    change (allOnesZ (Fin 7) (Fin 7) - K)ᵀ = allOnesZ (Fin 7) (Fin 7) - K
    rw [Matrix.transpose_sub,J_transpose,show Kᵀ = K from hK]
  have hfBit (i j : Fin 7) :
      (allOnesZ (Fin 7) (Fin 7) - K) i j = 0 ∨ (allOnesZ (Fin 7) (Fin 7) - K) i j = 1 := by
    rcases hkbit i j with h | h <;> simp [allOnesZ,h]
  exact ⟨K,hms,hmb,hmr,hm2,hfSym,hfBit,hfr,hf2⟩

end A352801Completion


end

section
/- Component CompletionDerive.lean -/
open Matrix
open scoped BigOperators
namespace A352801Completion
variable {α : Type*} [Fintype α] [DecidableEq α]

theorem old_class_gram (A : Matrix α α ℤ) (cls : α → Option (Fin 7)) (q : ℤ)
    (hA : A.IsSymm) (hbitA : ∀ a b, A a b = 0 ∨ A a b = 1)
    (hrowsA : ∀ a, ∑ b, A a b = q + (if cls a = none then 1 else 0))
    (ho : ∀ a b, a ≠ b →
      (A*A) a b = if ∃ j, cls a = some j ∧ cls b = some j then 0 else 1) :
    A*A + indicator cls * (indicator cls)ᵀ = allOnesZ α α + q • (1 : Matrix α α ℤ) := by
  ext a b
  change (A*A) a b + (indicator cls * (indicator cls)ᵀ) a b =
    (allOnesZ α α + q • (1 : Matrix α α ℤ)) a b
  rw [indicator_intersection]
  by_cases hab : a = b
  · subst b
    have hAaa : (A*A) a a = ∑ b, A a b := by
      rw [Matrix.mul_apply]
      apply Finset.sum_congr rfl
      intro b _
      have hb : A b a = A a b := congrFun (congrFun hA a) b
      rw [hb]
      rcases hbitA a b with h | h <;> simp [h]
    rw [hAaa, hrowsA, Matrix.add_apply, diag_q_apply]
    cases h : cls a <;> simp [h, allOnesZ] <;> ring
  · rw [ho a b hab]
    simp only [Matrix.add_apply, allOnesZ, diag_q_apply, if_neg hab, add_zero]
    split <;> simp

theorem class_high_and_balance (A : Matrix α α ℤ) (cls : α → Option (Fin 7))
    (q : ℤ) (hA : A.IsSymm) (hbitA : ∀ a b, A a b = 0 ∨ A a b = 1)
    (hrowsA : ∀ a, ∑ b, A a b = q + (if cls a = none then 1 else 0))
    (hne : ∀ i, ∃ a, cls a = some i)
    (ho : ∀ a b, a ≠ b →
      (A*A) a b = if ∃ j, cls a = some j ∧ cls b = some j then 0 else 1) :
    (∀ a i, cls a = none → (A * indicator cls) a i = 1) ∧
    (∀ a b i j, cls a = some i → cls b = some j →
      (A * indicator cls) a j = (A * indicator cls) b i) := by
  let X := indicator cls
  let E := X*Xᵀ
  have hg : A*A+E = allOnesZ α α + q • (1 : Matrix α α ℤ) :=
    old_class_gram A cls q hA hbitA hrowsA ho
  have hc : A*E-E*A = A*allOnesZ α α-allOnesZ α α*A := by
    calc
      A*E-E*A = (A*(A*A)+A*E)-((A*A)*A+E*A) := by
        simp only [Matrix.mul_assoc]
        abel
      _ = A*(A*A+E)-(A*A+E)*A := by rw [Matrix.mul_add,Matrix.add_mul]
      _ = A*(allOnesZ α α+q • (1 : Matrix α α ℤ))-(allOnesZ α α+q • (1 : Matrix α α ℤ))*A := by rw [hg]
      _ = A*allOnesZ α α-allOnesZ α α*A := by
        rw [Matrix.mul_add,Matrix.add_mul,Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_one,Matrix.one_mul]
        abel
  have hE : Eᵀ=E := by simp [E,Matrix.transpose_mul]
  have hEA (a b : α) : (E*A) a b = (A*E) b a := by
    have hh : (A*E)ᵀ=E*A := by
      rw [Matrix.transpose_mul,hE,show Aᵀ=A from hA]
    exact (congrFun (congrFun hh a) b).symm
  have hAE (a b : α) : (A*E) a b =
      match cls b with | none => 0 | some i => (A*X) a i := by
    rw [show A*E=(A*X)*Xᵀ by simp [E,Matrix.mul_assoc]]
    rw [Matrix.mul_apply]
    cases h : cls b <;> simp [X,indicator,h,mul_ite]
  have hJ (a b : α) : (A*allOnesZ α α-allOnesZ α α*A) a b =
      (if cls a = none then 1 else 0) - (if cls b = none then 1 else 0) := by
    simp only [Matrix.sub_apply,Matrix.mul_apply,allOnesZ,mul_one,one_mul]
    have ha (x : α) : A x b = A b x := congrFun (congrFun hA b) x
    simp only [ha, hrowsA]
    omega
  have he (a b : α) :
      (match cls b with | none => 0 | some j => (A*X) a j) -
      (match cls a with | none => 0 | some i => (A*X) b i) =
      (if cls a = none then 1 else 0) - (if cls b = none then 1 else 0) := by
    have hh := congrFun (congrFun hc a) b
    change (A*E) a b - (E*A) a b = (A*allOnesZ α α-allOnesZ α α*A) a b at hh
    rw [hEA,hAE,hAE,hJ] at hh
    exact hh
  constructor
  · intro a i ha
    obtain ⟨b,hb⟩ := hne i
    simpa [ha,hb,X] using he a b
  · intro a b i j ha hb
    have hh := he a b
    simp [ha,hb,X] at hh
    omega

theorem completion7_from_classes (A : Matrix α α ℤ) (cls : α → Option (Fin 7))
    (q : ℤ) (hA : A.IsSymm) (hbitA : ∀ a b, A a b = 0 ∨ A a b = 1)
    (hrowsA : ∀ a, ∑ b, A a b = q + (if cls a = none then 1 else 0))
    (hcount : ∀ i, ∑ a, indicator cls a i = q-2)
    (hne : ∀ i, ∃ a, cls a = some i)
    (ho : ∀ a b, a ≠ b →
      (A*A) a b = if ∃ j, cls a = some j ∧ cls b = some j then 0 else 1)
    (h4 : ∀ a, cls a ≠ none → (∑ b, if cls b = none then 0 else A a b) = 4) :
    ∃ K : Matrix (Fin 7) (Fin 7) ℤ,
      let M := completion7 A cls K
      let F := allOnesZ (Fin 7) (Fin 7) - K
      M.IsSymm ∧ (∀ a b, M a b = 0 ∨ M a b = 1) ∧ (∀ a, ∑ b, M a b = q+1) ∧
      M*M = allOnesZ (α ⊕ Fin 7) (α ⊕ Fin 7) + q • (1 : Matrix (α ⊕ Fin 7) (α ⊕ Fin 7) ℤ) ∧
      F.IsSymm ∧ (∀ i j, F i j = 0 ∨ F i j = 1) ∧ (∀ i, ∑ j, F i j = 3) ∧
      F*F = allOnesZ (Fin 7) (Fin 7) + (2 : ℤ) • (1 : Matrix (Fin 7) (Fin 7) ℤ) := by
  obtain ⟨hh,hb⟩ := class_high_and_balance A cls q hA hbitA hrowsA hne ho
  exact completion7_from_balance A cls q hA hbitA hrowsA hcount hne ho hh hb h4

end A352801Completion


end

section
/- Component PolarityObstruction.lean -/
/-! # Absolute-point obstruction for the A352801 counterexample -/


open scoped BigOperators
open Matrix

namespace A352801.Polarity

/-- A real symmetric trace that is rational must be zero when a matrix is
annihilated by X(X²-q) and √q is irrational. -/
theorem rational_trace_eq_zero
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : A.IsHermitian)
    {q : ℕ} (hq : ¬ IsSquare q)
    (hc : A * A * A = (q : ℝ) • A)
    (r : ℚ) (hr : A.trace = (r : ℝ)) :
    A.trace = 0 := by
  classical
  let f := Unitary.conjStarAlgAut ℝ _ (star hA.eigenvectorUnitary)
  have hD : f A = Matrix.diagonal hA.eigenvalues :=
    hA.conjStarAlgAut_star_eigenvectorUnitary
  have hP := congrArg f hc
  simp only [map_mul, map_smul, hD, Matrix.diagonal_mul_diagonal] at hP
  have he (i : ι) : ∃ z : ℤ, hA.eigenvalues i = (z : ℝ) * Real.sqrt q := by
    have heq := congrArg (fun M : Matrix ι ι ℝ => M i i) hP
    simp only [Matrix.diagonal_apply_eq, Matrix.smul_apply, smul_eq_mul] at heq
    have h' : hA.eigenvalues i * (hA.eigenvalues i ^ 2 - q) = 0 := by nlinarith
    rcases mul_eq_zero.mp h' with h | h
    · exact ⟨0, by simp [h]⟩
    · have hsq : Real.sqrt q ^ 2 = (q : ℝ) := Real.sq_sqrt (Nat.cast_nonneg _)
      have hh : (hA.eigenvalues i - Real.sqrt q) * (hA.eigenvalues i + Real.sqrt q) = 0 :=
        by nlinarith
      rcases mul_eq_zero.mp hh with h1 | h1
      · exact ⟨1, by push_cast; nlinarith⟩
      · exact ⟨-1, by push_cast; nlinarith⟩
  choose z hz using he
  have hs : A.trace = ((∑ i, z i : ℤ) : ℝ) * Real.sqrt q := by
    rw [hA.trace_eq_sum_eigenvalues]
    simp_rw [hz]
    change (∑ i, (z i : ℝ) * Real.sqrt q) = ((∑ i, z i : ℤ) : ℝ) * Real.sqrt q
    simp only [Int.cast_sum, Finset.sum_mul]
  by_cases h0 : (∑ i, z i) = 0
  · simp [hs,h0]
  · have hrat : ((r / ((∑ i, z i : ℤ) : ℚ) : ℚ) : ℝ) = Real.sqrt q := by
      push_cast
      apply (div_eq_iff (by exact_mod_cast h0)).mpr
      calc
        (r : ℝ) = A.trace := hr.symm
        _ = ((∑ i, z i : ℤ) : ℝ) * Real.sqrt q := hs
        _ = Real.sqrt q * ((∑ i, z i : ℤ) : ℝ) := mul_comm _ _
        _ = Real.sqrt q * (∑ i, (z i : ℝ)) := by rw [Int.cast_sum]
    have hI := irrational_sqrt_natCast_iff.mpr hq
    exact (hI ⟨r / ((∑ i, z i : ℤ) : ℚ), hrat⟩).elim

end A352801.Polarity


open scoped BigOperators
open Matrix

namespace A352801.Polarity

def ones {ι R : Type*} [One R] : Matrix ι ι R := fun _ _ => 1

def absOn {ι : Type*} [Fintype ι] (A : Matrix ι ι ℕ) (i : ι) : ℕ :=
  ∑ j, A i j * A j j

lemma zmod_two_add_self (x : ZMod 2) : x + x = 0 := by
  rw [← two_mul]
  exact zero_mul x

lemma sum_symmetric_zmod2 {ι : Type*} [Fintype ι]
    (f : ι → ι → ZMod 2) (h : ∀ i j, f i j = f j i) :
    (∑ i, ∑ j, f i j) = ∑ i, f i i := by
  classical
  let g : ι × ι → ZMod 2 := fun ij => f ij.1 ij.2
  have hoff : (∑ p ∈ Finset.univ.filter (fun p : ι × ι => ¬ p.1 = p.2), g p) = 0 := by
    apply Finset.sum_involution (fun p _ => (p.2, p.1))
    · intro p _
      change f p.1 p.2 + f p.2 p.1 = 0
      rw [← h p.1 p.2]
      exact zmod_two_add_self _
    · intro p hp _
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
      exact fun h' => hp (congrArg Prod.snd h')
    · intro p hp
      simpa [Finset.mem_filter, eq_comm] using hp
    · intro p _
      rfl
  have hdiag : (∑ p ∈ Finset.univ.filter (fun p : ι × ι => p.1 = p.2), g p) =
      ∑ i, f i i := by
    simp [Finset.sum_filter, Fintype.sum_prod_type, g]
  rw [← add_zero (∑ i, f i i), ← hoff, ← hdiag,
    Finset.sum_filter_add_sum_filter_not (s := Finset.univ)]
  exact (Fintype.sum_prod_type g).symm

lemma cube_diag_zmod2 {ι : Type*} [Fintype ι]
    (A : Matrix ι ι (ZMod 2)) (hA : ∀ i j, A i j = A j i)
    (hb : ∀ i j, A i j = 0 ∨ A i j = 1) (i : ι) :
    (A*A*A) i i = ∑ j, A i j * A j j := by
  simp only [Matrix.mul_apply, Finset.sum_mul]
  rw [sum_symmetric_zmod2 (fun j k => A i k * A k j * A j i)]
  · apply Finset.sum_congr rfl
    intro j _
    rw [hA j i]
    rcases hb i j with h | h <;> simp [h]
  · intro j k
    rw [hA k j, hA j i, hA k i]
    ring

section Incidence
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable (A : Matrix ι ι ℕ) (q : ℕ)

lemma cube_incidence
    (hs : ∀ i j, A i j = A j i)
    (hr : ∀ i, ∑ j, A i j = q+1)
    (hh : A*A = q • (1 : Matrix ι ι ℕ) + ones) :
    A*A*A = q • A + (q+1) • ones := by
  have hJ : ones * A = (q+1) • (ones : Matrix ι ι ℕ) := by
    ext i j
    simp only [Matrix.mul_apply, ones, one_mul, Matrix.smul_apply, nsmul_eq_mul, mul_one]
    simp_rw [hs _ j]
    exact hr j
  rw [hh, add_mul, smul_mul_assoc, one_mul, hJ]

lemma absOn_cast_zmod2
    (hs : ∀ i j, A i j = A j i)
    (hb : ∀ i j, A i j = 0 ∨ A i j = 1)
    (hr : ∀ i, ∑ j, A i j = q+1)
    (hh : A*A = q • (1 : Matrix ι ι ℕ) + ones)
    (i : ι) :
    (absOn A i : ZMod 2) = (q : ZMod 2) * (A i i : ZMod 2) + (q+1 : ℕ) := by
  let B : Matrix ι ι (ZMod 2) := fun i j => A i j
  have h := cube_diag_zmod2 B (fun i j => by simp [B, hs i j])
    (fun i j => by rcases hb i j with h|h <;> simp [B,h]) i
  have hL : ((A*A*A) i i : ZMod 2) = (B*B*B) i i := by
    simp_rw [Matrix.mul_apply]
    simp only [Nat.cast_sum, Nat.cast_mul, B]
  have h1 : ((A*A*A) i i : ZMod 2) = (absOn A i : ZMod 2) := by
    rw [hL,h]
    simp only [Nat.cast_sum, Nat.cast_mul, absOn, B]
  have h2 : (A*A*A) i i = q*A i i+(q+1) := by
    rw [cube_incidence A q hs hr hh]
    simp only [Matrix.add_apply, Matrix.smul_apply]
    simp [ones,nsmul_eq_mul]
  rw [h2, Nat.cast_add, Nat.cast_mul] at h1
  exact h1.symm

end Incidence
end A352801.Polarity


open scoped BigOperators
open Matrix

namespace A352801.Polarity

section Incidence
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {A : Matrix ι ι ℕ} {q : ℕ}

/-- Including loops, two distinct absolute points cannot be adjacent. -/
lemma disjoint_absolute
    (hh : A*A = q • (1 : Matrix ι ι ℕ) + ones)
    {i j : ι} (hij : i ≠ j) (hi : A i i = 1) (hj : A j j = 1) :
    A i j ≠ 1 := by
  intro h
  have h2 : A i i * A i j + A i j * A j j ≤ (A*A) i j := by
    rw [Matrix.mul_apply]
    have L := Finset.sum_le_sum_of_subset_of_nonneg
      (f := fun k => A i k * A k j) (Finset.subset_univ ({i,j} : Finset ι))
      (fun _ _ _ => Nat.zero_le _)
    simpa [Finset.sum_pair hij] using L
  have h₁ : (A*A) i j = 1 := by
    rw [hh]
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, if_neg hij, smul_zero,
      zero_add, ones]
  simpa [hi, hj, h, h₁] using h2

lemma absOn_eq_one_of_absolute
    (hb : ∀ i j, A i j = 0 ∨ A i j = 1)
    (hh : A*A = q • (1 : Matrix ι ι ℕ) + ones)
    {i : ι} (hi : A i i = 1) :
    absOn A i = 1 := by
  unfold absOn
  rw [Finset.sum_eq_single i]
  · simp [hi]
  · intro j _ hji
    rcases hb j j with hj | hj
    · simp [hj]
    · rcases hb i j with hj' | hj'
      · simp [hj']
      · exact (disjoint_absolute hh hji.symm hi hj hj').elim
  · simp

lemma one_le_absOn_of_incidence {p i : ι}
    (hip : A i p = 1) (hp : A p p = 1) : 1 ≤ absOn A i := by
  have H : A i p * A p p ≤ absOn A i :=
    Finset.single_le_sum (f := fun j => A i j * A j j) (fun _ _ => Nat.zero_le _) (Finset.mem_univ p)
  simpa [hip,hp] using H

lemma absOn_sum_incidence
    (hh : A*A = q • (1 : Matrix ι ι ℕ) + ones) (i : ι) :
    (∑ j, A i j * absOn A j) = q * A i i + A.trace := by
  change (A.mulVec (A.mulVec (fun j => A j j))) i = _
  rw [Matrix.mulVec_mulVec, hh, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]
  simp only [Pi.add_apply, Pi.smul_apply, nsmul_eq_mul]
  congr 1
  simp [Matrix.mulVec, dotProduct, Matrix.trace, Matrix.diag, ones]

/-- With q odd, q+1 absolute points are an arc: every line contains at most two. -/
theorem odd_absOn_le_two (hodd : (q : ZMod 2) = 1)
    (hs : ∀ i j, A i j = A j i)
    (hb : ∀ i j, A i j = 0 ∨ A i j = 1)
    (hr : ∀ i, ∑ j, A i j = q+1)
    (hh : A*A = q • (1 : Matrix ι ι ℕ) + ones)
    (ht : A.trace = q+1) (i : ι) :
    absOn A i ≤ 2 := by
  classical
  by_contra! hbad
  have hSome : ∃ p, A i p = 1 ∧ A p p = 1 := by
    by_contra! hn
    have h0 : absOn A i = 0 := by
      unfold absOn
      apply Finset.sum_eq_zero
      intro j _
      rcases hb i j with h | h
      · simp [h]
      · rcases hb j j with b | b
        · simp [b]
        · exact (hn j h b).elim
    omega
  obtain ⟨p,hip,hp⟩ := hSome
  have hpi : A p i = 1 := (hs p i).trans hip
  have hpni : p ≠ i := by
    intro e
    subst p
    have ee := absOn_eq_one_of_absolute hb hh hp
    omega
  have he : ∀ j, j ≠ p → A p j = 1 → 2 ≤ absOn A j := by
    intro j hjp hj
    have hj0 : A j j = 0 := (hb j j).resolve_right (fun jabs =>
      disjoint_absolute hh hjp.symm hp jabs hj)
    have hl := one_le_absOn_of_incidence (A := A) ((hs j p).trans hj) hp
    have hz := absOn_cast_zmod2 A q hs hb hr hh j
    simp only [Nat.cast_add, hodd, hj0, Nat.cast_zero, Nat.cast_one, mul_zero, zero_add,
      zmod_two_add_self] at hz
    have hm : 2 ∣ absOn A j := (ZMod.natCast_eq_zero_iff _ 2).mp hz
    omega
  let base : ι → ℕ := fun j => A p j * (if j=p then 1 else 2)
  have hbase : (∑ j, base j) + 1 = 2 * (q+1) := by
    have hterm (j : ι) : base j + (if j=p then 1 else 0) = 2*A p j := by
      by_cases e : j=p
      · subst j; simp [base,hp]
      · simp [base,e,mul_comm]
    calc
      (∑ j, base j) + 1 = ∑ j, (base j + (if j=p then 1 else 0)) := by
        rw [Finset.sum_add_distrib]
        simp
      _ = ∑ j, 2*A p j := by simp_rw [hterm]
      _ = 2*(q+1) := by rw [← Finset.mul_sum, hr]
  have hsum : (∑ j, A p j * absOn A j) = 2*q+1 := by
    rw [absOn_sum_incidence hh p, ht, hp]
    omega
  have hlt : (∑ j, base j) < ∑ j, A p j * absOn A j := by
    apply Finset.sum_lt_sum
    · intro j _
      by_cases e : j=p
      · subst j; simp [base,hp,absOn_eq_one_of_absolute hb hh hp]
      · rcases hb p j with z | o
        · simp [base,z]
        · simp [base,e,o,he j e o]
    · exact ⟨i,Finset.mem_univ i, by simpa [base,hpni.symm,hpi] using hbad⟩
  omega

/-- A size-three absolute set in a symmetric plane of order 2 is collinear. -/
theorem fano_absOn_ge_three
    (hs : ∀ i j, A i j = A j i)
    (hb : ∀ i j, A i j = 0 ∨ A i j = 1)
    (hr : ∀ i, ∑ j, A i j = 3)
    (hh : A*A = (2 : ℕ) • (1 : Matrix ι ι ℕ) + ones)
    (ht : A.trace = 3) :
    ∃ i, 3 ≤ absOn A i := by
  classical
  by_contra! hle
  have hone (i : ι) : absOn A i = 1 := by
    have hp := absOn_cast_zmod2 A 2 hs hb hr hh i
    have h1 : (absOn A i : ZMod 2) = (1 : ℕ) := by
      have s2 : (2 : ZMod 2) = 0 := rfl
      change (absOn A i : ZMod 2) = 1
      have e : (absOn A i : ZMod 2) = 3 := by simpa [s2] using hp
      exact e.trans (by decide : (3 : ZMod 2) = 1)
    have hmod := (ZMod.natCast_eq_natCast_iff _ _ 2).mp h1
    have hN := hle i
    unfold Nat.ModEq at hmod
    omega
  have hExists : ∃ p, A p p = 1 := by
    by_contra! h
    have h0 : A.trace = 0 := by
      unfold Matrix.trace
      apply Finset.sum_eq_zero
      intro i _
      exact (hb i i).resolve_right (h i)
    omega
  obtain ⟨p,hp⟩ := hExists
  have h := absOn_sum_incidence hh p
  simp_rw [hone, mul_one] at h
  rw [hr, ht, hp] at h
  omega

end Incidence
end A352801.Polarity


open scoped BigOperators
open Matrix

namespace A352801.Polarity

theorem plane_trace {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℕ) (q : ℕ) (hq : ¬ IsSquare q)
    (hn : Fintype.card ι = q*q+q+1)
    (hs : ∀ i j, A i j = A j i)
    (hr : ∀ i, ∑ j, A i j = q+1)
    (hh : A*A = q • (1 : Matrix ι ι ℕ) + ones) :
    A.trace = q+1 := by
  classical
  let N := Fintype.card ι
  have hN : (N : ℝ) = (q : ℝ)^2 + q + 1 := by
    simp only [N,hn, Nat.cast_add, Nat.cast_mul, Nat.cast_one, pow_two]
  have hN0 : (N : ℝ) ≠ 0 := by rw [hN]; positivity
  let R : Matrix ι ι ℝ := fun i j => A i j
  let allOnesZ : Matrix ι ι ℝ := ones
  let Q : Matrix ι ι ℝ := (N : ℝ)⁻¹ • allOnesZ
  let c : ℝ := q+1
  let L : Matrix ι ι ℝ := c • Q
  let B : Matrix ι ι ℝ := R - L
  have hQdef : Q = (N : ℝ)⁻¹ • allOnesZ := rfl
  have hLdef : L = c • Q := rfl
  have hBdef : B = R - L := rfl
  have hAA : R*R = (q : ℝ) • (1 : Matrix ι ι ℝ) + allOnesZ := by
    ext i j
    have h' : (∑ k, A i k * A k j) = q*(if i=j then (1:ℕ) else 0)+1 := by
      rw [← Matrix.mul_apply, hh]
      simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, ones]
      rfl
    have u := congrArg (fun x : ℕ => (x:ℝ)) h'
    rw [Matrix.mul_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply]
    simpa only [Nat.cast_mul, Nat.cast_sum, Nat.cast_add, Nat.cast_one, Nat.cast_zero,
      apply_ite, R, allOnesZ, ones, smul_eq_mul] using u
  have hRJ : R*allOnesZ = c • allOnesZ := by
    ext i j
    rw [Matrix.mul_apply, Matrix.smul_apply]
    change (∑ k, (A i k : ℝ) * 1) = ((q:ℝ)+1)*1
    simp only [mul_one]
    exact_mod_cast hr i
  have hJR : allOnesZ*R = c • allOnesZ := by
    ext i j
    rw [Matrix.mul_apply, Matrix.smul_apply]
    change (∑ k, 1 * (A k j : ℝ)) = ((q:ℝ)+1)*1
    simp only [one_mul,mul_one]
    have hc' : ∑ k, A k j = q+1 := by simpa only [hs _ j] using hr j
    exact_mod_cast hc'
  have hJJ : allOnesZ*allOnesZ = (N : ℝ) • allOnesZ := by
    ext i j
    simp [Matrix.mul_apply, allOnesZ, ones, N]
  have hRQ : R*Q = c • Q := by rw [hQdef, mul_smul_comm,hRJ,smul_comm]
  have hQR : Q*R = c • Q := by rw [hQdef,smul_mul_assoc,hJR,smul_comm]
  have hQQ : Q*Q=Q := by
    rw [hQdef, smul_mul_assoc, mul_smul_comm, hJJ, ← smul_assoc, ← smul_assoc]
    simp [smul_eq_mul,hN0]
  have hJQ : allOnesZ = (N:ℝ) • Q := by
    rw [hQdef, ←smul_assoc]
    simp [smul_eq_mul,hN0]
  have hRL : R*L = c • L := by rw [hLdef, mul_smul_comm, hRQ]
  have hLR : L*R = c • L := by rw [hLdef, smul_mul_assoc, hQR]
  have hLL : L*L = c • L := by rw [hLdef, smul_mul_assoc, mul_smul_comm, hQQ]
  have hBL : Q*B = 0 := by rw [hBdef,mul_sub,hQR,hLdef,mul_smul_comm,hQQ,sub_self]
  have hBB : B*B = (q:ℝ) • ((1 : Matrix ι ι ℝ)-Q) := by
    rw [hBdef,sub_mul,mul_sub,mul_sub,hAA,hRL,hLR,hLL,sub_self,sub_zero,hLdef,←smul_assoc]
    have hD : (N:ℝ) - c*c = -(q:ℝ) := by rw [hN]; dsimp [c]; ring
    rw [hJQ, add_sub_assoc]
    change (q:ℝ)•(1 : Matrix ι ι ℝ) + ((N:ℝ)•Q-(c*c)•Q) = _
    rw [←sub_smul,hD,neg_smul,←sub_eq_add_neg,smul_sub]
  have hBBB : B*B*B = (q:ℝ)•B := by rw [hBB,smul_mul_assoc,sub_mul,one_mul,hBL,sub_zero]
  have hHerm : B.IsHermitian := by
    ext i j
    rw [Matrix.conjTranspose_apply]
    change ((A j i : ℝ) - c*((N:ℝ)⁻¹*1)) = ((A i j : ℝ)-c*((N:ℝ)⁻¹*1))
    rw [hs j i]
  have hTrQ : Q.trace = 1 := by
    have hTrJ : allOnesZ.trace = (N:ℝ) := by simp [Matrix.trace, Matrix.diag, allOnesZ, ones, N]
    rw [hQdef, Matrix.trace_smul,hTrJ,smul_eq_mul,inv_mul_cancel₀ hN0]
  have hTrR : R.trace = (A.trace : ℝ) := by
    simp [Matrix.trace, Matrix.diag, R]
  have hTrB : B.trace = (A.trace : ℝ) - (q+1) := by
    rw [hBdef, Matrix.trace_sub, hLdef, Matrix.trace_smul, hTrQ,hTrR]
    simp [c]
  have hCast : B.trace = (((A.trace : ℚ) - ((q:ℚ)+1) : ℚ) : ℝ) := by
    rw [hTrB]
    push_cast <;> ring
  have hzero := rational_trace_eq_zero hHerm hq hBBB ((A.trace : ℚ) - ((q:ℚ)+1)) hCast
  have e : (A.trace : ℝ) = (q:ℝ)+1 := by linarith [hTrB,hzero]
  exact_mod_cast e

end A352801.Polarity


open scoped BigOperators
open Matrix

namespace A352801.Polarity

lemma not_square_two : ¬ IsSquare (2:ℕ) := by
  rintro ⟨r,hr⟩
  have h : r ≤ 1 := by
    by_contra! H
    have h2 : 2 ≤ r := by omega
    have K := Nat.mul_le_mul h2 h2
    omega
  have K := Nat.mul_le_mul h h
  omega

lemma not_square_125 : ¬ IsSquare (125:ℕ) := by
  rintro ⟨r,hr⟩
  have h : r ≤ 11 := by
    by_contra! H
    have h2 : 12 ≤ r := by omega
    have K := Nat.mul_le_mul h2 h2
    omega
  have K := Nat.mul_le_mul h h
  omega

lemma absOn_le_of_embedding {ι κ : Type*} [Fintype ι] [Fintype κ]
    (A : Matrix ι ι ℕ) (F : Matrix κ κ ℕ)
    (e : κ ↪ ι) (hF : ∀ i j, F i j = A (e i) (e j)) (i : κ) :
    absOn F i ≤ absOn A (e i) := by
  classical
  have hImage : absOn F i =
      ∑ x ∈ Finset.univ.image e, A (e i) x * A x x := by
    rw [Finset.sum_image (fun _ _ _ _ h => e.injective h)]
    simp only [absOn,hF]
  rw [hImage]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
    (fun _ _ _ => Nat.zero_le _)

theorem no_fano_polarity_embedding
    {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (q : ℕ) (A : Matrix ι ι ℕ) (F : Matrix κ κ ℕ)
    (hq : ¬ IsSquare q) (hodd : (q : ZMod 2) = 1)
    (hn : Fintype.card ι = q*q+q+1)
    (hs : ∀ i j, A i j = A j i)
    (hbin : ∀ i j, A i j = 0 ∨ A i j = 1)
    (hr : ∀ i, ∑ j, A i j = q+1)
    (hh : A*A = q • (1 : Matrix ι ι ℕ) + ones)
    (hnF : Fintype.card κ = 7)
    (hrF : ∀ i, ∑ j, F i j = 3)
    (hhF : F*F = (2 : ℕ) • (1 : Matrix κ κ ℕ) + ones)
    (e : κ ↪ ι) (hin : ∀ i j, F i j = A (e i) (e j)) :
    False := by
  have hsF : ∀ i j, F i j = F j i := by
    intro i j
    rw [hin,hin,hs]
  have hbF : ∀ i j, F i j = 0 ∨ F i j = 1 := by
    intro i j
    rw [hin]
    exact hbin _ _
  have htA := plane_trace A q hq hn hs hr hh
  have htF : F.trace = 3 :=
    plane_trace F 2 not_square_two hnF hsF hrF hhF
  obtain ⟨ip,h3⟩ := fano_absOn_ge_three hsF hbF hrF hhF htF
  have H := absOn_le_of_embedding A F e hin ip
  have h2 := odd_absOn_le_two hodd hs hbin hr hh htA (e ip)
  omega

theorem no_fano_polarity_embedding_125
    {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (A : Matrix ι ι ℕ) (F : Matrix κ κ ℕ)
    (hn : Fintype.card ι = 15751)
    (hs : ∀ i j, A i j = A j i)
    (hbin : ∀ i j, A i j = 0 ∨ A i j = 1)
    (hr : ∀ i, ∑ j, A i j = 126)
    (hh : A*A = (125 : ℕ) • (1 : Matrix ι ι ℕ) + ones)
    (hnF : Fintype.card κ = 7)
    (hrF : ∀ i, ∑ j, F i j = 3)
    (hhF : F*F = (2 : ℕ) • (1 : Matrix κ κ ℕ) + ones)
    (e : κ ↪ ι) (hin : ∀ i j, F i j = A (e i) (e j)) :
    False :=
  no_fano_polarity_embedding 125 A F not_square_125 (by decide) hn hs hbin hr hh hnF hrF hhF e hin


end A352801.Polarity


end

section
/- Component Transport27.lean -/
open Matrix
open scoped BigOperators

namespace A352801Completion
open A352801.Polarity

private def asNat {α : Type*} (M : Matrix α α ℤ) : Matrix α α ℕ :=
  fun i j => (M i j).toNat

private lemma asNat_cast {α : Type*} (M : Matrix α α ℤ)
    (hb : ∀ i j, M i j = 0 ∨ M i j = 1) (i j : α) :
    (asNat M i j : ℤ) = M i j := by
  rcases hb i j with h | h <;> simp [asNat,h]

private lemma asNat_bit {α : Type*} (M : Matrix α α ℤ)
    (hb : ∀ i j, M i j = 0 ∨ M i j = 1) (i j : α) :
    asNat M i j = 0 ∨ asNat M i j = 1 := by
  rcases hb i j with h | h <;> simp [asNat,h]

private lemma asNat_symm {α : Type*} (M : Matrix α α ℤ) (h : M.IsSymm)
    (i j : α) : asNat M i j = asNat M j i := by
  exact congrArg Int.toNat ((congrFun (congrFun h i) j).symm)

private lemma asNat_rows {α : Type*} [Fintype α] (M : Matrix α α ℤ)
    (hb : ∀ i j, M i j = 0 ∨ M i j = 1) (m : ℕ)
    (hr : ∀ i, ∑ j, M i j = (m : ℤ)) (i : α) :
    (∑ j, asNat M i j) = m := by
  apply Int.ofNat.inj
  change ((∑ j, asNat M i j : ℕ) : ℤ) = (m : ℤ)
  simp only [Nat.cast_sum, asNat_cast M hb]
  exact hr i

private lemma asNat_sq {α : Type*} [Fintype α] [DecidableEq α] (M : Matrix α α ℤ)
    (hb : ∀ i j, M i j = 0 ∨ M i j = 1) (n : ℕ)
    (hh : M*M = allOnesZ α α + (n : ℤ) • (1 : Matrix α α ℤ)) :
    asNat M * asNat M = n • (1 : Matrix α α ℕ) + ones := by
  let C : Matrix α α ℕ := n • (1 : Matrix α α ℕ) + ones
  change asNat M * asNat M = C
  ext i j
  apply Int.ofNat.inj
  change (((asNat M * asNat M) i j : ℕ) : ℤ) = (C i j : ℤ)
  have hL : (((asNat M * asNat M) i j : ℕ) : ℤ) = (M*M) i j := by
    simp only [Matrix.mul_apply, Nat.cast_sum, Nat.cast_mul, asNat_cast M hb]
  have hC : C i j = n * (if i=j then 1 else 0) + 1 := by
    simp only [C, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, ones]
    rfl
  rw [hL, hh, hC, Matrix.add_apply, diag_q_apply]
  simp only [allOnesZ, Nat.cast_add, Nat.cast_mul]
  by_cases e : i=j <;> simp [e,add_comm]

private lemma not_square_27 : ¬ IsSquare (27:ℕ) := by
  rintro ⟨r,hr⟩
  have h : r ≤ 5 := by
    by_contra! H
    have h2 : 6 ≤ r := by omega
    have K := Nat.mul_le_mul h2 h2
    omega
  have K := Nat.mul_le_mul h h
  omega

theorem no_completion7_from_classes_27
    (A : Matrix (Fin 750) (Fin 750) ℤ) (cls : Fin 750 → Option (Fin 7))
    (hA : A.IsSymm) (hbitA : ∀ a b, A a b = 0 ∨ A a b = 1)
    (hrowsA : ∀ a, ∑ b, A a b = 27 + (if cls a = none then 1 else 0))
    (hcount : ∀ i, ∑ a, indicator cls a i = 25)
    (hne : ∀ i, ∃ a, cls a = some i)
    (ho : ∀ a b, a ≠ b →
      (A*A) a b = if ∃ j, cls a = some j ∧ cls b = some j then 0 else 1)
    (h4 : ∀ a, cls a ≠ none → (∑ b, if cls b = none then 0 else A a b) = 4) :
    False := by
  obtain ⟨K, hs, hb, hr, hsq, hfs, hfb, hfr, hfsq⟩ :=
    completion7_from_classes A cls 27 hA hbitA hrowsA hcount hne ho h4
  let M := completion7 A cls K
  let F := allOnesZ (Fin 7) (Fin 7) - K
  let e : Fin 7 ↪ (Fin 750 ⊕ Fin 7) := ⟨Sum.inr, fun _ _ hij => Sum.inr.inj hij⟩
  exact no_fano_polarity_embedding 27 (asNat M) (asNat F) not_square_27 (by decide) (by simp)
    (asNat_symm M hs) (asNat_bit M hb) (asNat_rows M hb 28 hr)
    (asNat_sq M hb 27 hsq) (by simp)
    (asNat_rows F hfb 3 hfr) (asNat_sq F hfb 2 hfsq) e (fun _ _ => rfl)

end A352801Completion


end

section
/- Component SymmetricEndpoint27.lean -/
namespace A352801Disproof
open OMA.S_oeis_a352801 Matrix A352801Cliques A352801Completion
open scoped BigOperators

theorem false_of_q27_structure
    (S : Finset (Fin 750 × Fin 750))
    (hs : Symm S) (hr : RectFree S) (hsz : S.card = 20825)
    (low : Fin 750 → Prop) [DecidablePred low]
    (hdegree : ∀ i, (rowSupport S i).card = 27 + (if low i then 0 else 1))
    (hhigh : ∀ i j, i ≠ j → (¬ low i ∨ ¬ low j) →
       ((rowSupport S i) ∩ (rowSupport S j)).card = 1)
    (hLow4 : ∀ i, low i → RowPeel.row (Finset.univ.filter low) (boolOfOnes S) i = 4) :
    False := by
  let A := matrixOfOnes S
  have hAs : A.IsSymm := matrixOfOnes_transpose hs
  have hAb : ∀ i j, A i j = 0 ∨ A i j = 1 := matrixOfOnes_bit S
  have hR i : ∑ j, A i j = 27 + (if low i then 0 else 1) := by
    change (∑ j, matrixOfOnes S i j) = _
    rw [matrixOfOnes_row, hdegree]
    by_cases hi : low i <;> simp [hi]
  have hB (i : Subtype low) : (lowSupp low A i).card = 4 := by
    rw [lowSupp_filter_card]
    have he : (Finset.univ.filter (fun b => low b ∧ A i.val b = 1)) =
        ((Finset.univ : Finset (Fin 750)).filter low).filter (fun b => boolOfOnes S i.val b) := by
      ext j
      by_cases hj : (i.val,j) ∈ S <;> simp [A,matrixOfOnes,boolOfOnes,hj]
    rw [he]
    exact hLow4 i.val i.property
  have hCard : Fintype.card (Subtype low) = 175 := by
    rw [Fintype.card_subtype]
    exact low_count_of_total 27 20825 175 S hsz (by decide) low hdegree
  have hGram : A*A = allOnesZ (Fin 750) (Fin 750) + (27 : ℤ) •
    (1 : Matrix (Fin 750) (Fin 750) ℤ) - closedMatrix low (missing125 low A) :=
    gram_of_overlap 27 S hs hr low _ hdegree hhigh (by
      intro i j
      have hh := closed_support_formula low A hAs hAb i j
      have hI : (A*A) i j = (((rowSupport S i) ∩ (rowSupport S j)).card : ℤ) := by
        simpa only [matrixOfOnes_transpose hs] using matrixOfOnes_intersection S i j
      have hZ : (A*A) i j = 0 ↔ ((rowSupport S i) ∩ (rowSupport S j)).card = 0 := by
        rw [hI,Nat.cast_eq_zero]
      exact hh.trans (ite_cond_congr (propext (and_congr Iff.rfl (and_congr Iff.rfl (or_congr Iff.rfl hZ))))))
  obtain ⟨cls, hcls, hne, hcount, hGram'⟩ :=
    labels27 low A hAs hAb hGram hR hB (Fintype.card_fin _) hCard
  refine no_completion7_from_classes_27 A cls hAs hAb ?_ hcount hne ?_ ?_
  · intro i
    by_cases hi : low i
    · have hc : cls i ≠ none := fun e => (hcls i).1 e hi
      simpa [hi,hc] using hR i
    · simpa [hi,(hcls i).2 hi] using hR i
  · intro a b hab
    rw [hGram', Matrix.sub_apply, Matrix.add_apply, diag_q_apply, if_neg hab, indicator_intersection]
    simp only [A352801Completion.allOnesZ,add_zero]
    split <;> norm_num
  · exact low_sum_by_option low A cls hAb hB hcls

end A352801Disproof


end

section
/- Component Upper750.lean -/
namespace A352801Small
open OMA.S_oeis_a352801 A352801Disproof RowPeel
open scoped BigOperators

theorem symm_strict750 (S : Finset (Fin 750 × Fin 750))
    (hsym : Symm S) (hfree : RectFree S) : S.card < 20825 := by
  classical
  by_contra hgt
  have hge : 20825 ≤ S.card := by omega
  let v : Finset (Fin 750) := Finset.univ
  let e := boolOfOnes S
  let r := S.card-20825
  have E : (∑ i∈v,row v e i)=20825+r := by
    change (∑ i : Fin 750,row Finset.univ (boolOfOnes S) i)=20825+r
    rw [count_boolOfOnes]
    unfold r
    omega
  have hf := boolOfOnes_free hfree
  have hsym' := boolOfOnes_symm hsym
  have vn : v.card=750 := by simp [v]
  obtain ⟨r0, hdegrees, hLC, hHC, hLL⟩ := all_regular v e hf hsym' vn r E
  have hT : S.card=20825 := by unfold r at r0; omega
  let low (i : Fin 750) := row v e i ≤ 27
  have ideg (i : Fin 750) :
      (rowSupport S i).card = 27 + (if low i then 0 else 1) := by
    have hj := hdegrees i (Finset.mem_univ _)
    rw [← row_of_ones S i]
    change row v e i = _
    by_cases hi : low i
    · simp only [hi,if_true,Nat.add_zero]
      change row v e i ≤ 27 at hi
      omega
    · simp only [hi,if_false]
      change ¬ row v e i ≤ 27 at hi
      omega
  have ihigh (i k : Fin 750) (hik : i≠k) (hv : ¬ low i ∨ ¬ low k) :
      ((rowSupport S i) ∩ (rowSupport S k)).card=1 := by
    have K : ∃ j∈v,e i j=true ∧ e k j=true := by
      rcases hv with hi|hk
      · have H : i∈LLUpper27.highRows v v e := by
          apply Finset.mem_filter.mpr
          refine ⟨Finset.mem_univ _,?_⟩
          change ¬row v e i≤27 at hi
          omega
        exact high_pair_27 v e hf hsym' vn hdegrees hLC hHC hLL
          i k H (Finset.mem_univ _) hik
      · have H : k∈LLUpper27.highRows v v e := by
          apply Finset.mem_filter.mpr
          refine ⟨Finset.mem_univ _,?_⟩
          change ¬row v e k≤27 at hk
          omega
        obtain ⟨j,hj,hk',hi'⟩ := high_pair_27 v e hf hsym' vn hdegrees hLC hHC hLL
          k i H (Finset.mem_univ _) hik.symm
        exact ⟨j,hj,hi',hk'⟩
    obtain ⟨j,_,hi,hk⟩ := K
    have hj : j∈rowSupport S i ∩ rowSupport S k := by
      simp only [Finset.mem_inter,mem_rowSupport,←boolOfOnes_true]
      exact ⟨hi,hk⟩
    have pos := Finset.card_pos.mpr ⟨j,hj⟩
    have cap := support_rectFree_iff.1 hfree i k hik
    omega
  have ilow (i : Fin 750) (hi : low i) :
      RowPeel.row (Finset.univ.filter low) (boolOfOnes S) i = 4 := by
    have loi : i∈LLLower27.lowRows v v e := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩
    have four := LLLower27.low_row_exact_four v e hf hsym' vn hdegrees hLC hHC hLL i loi
    exact four
  exact false_of_q27_structure S hsym hfree hT low ideg ihigh ilow

end A352801Small


end

section
/- Component PackedData.lean -/
namespace Fig27Certificate

def packedRows : Array (Array (Nat × Nat)) := #[
  #[(28, 0xbb6ecbaeeaba6e8b9ee6b96e4b8ee2b86e0b7edeb76dcb6edab66d8b5ed6b56d4b4ed2), (27, 0x2d2ae69ea0e6893a34865fe78dc86b5925dd5c50527430f235cbc2846c1483807402), (28, 0xb4ab8a768299e4d8ce187f5e271dac6457656d404990b3c4d62eca02186b1443707001), (28, 0xb4acaabe949e65f9122a83df4765be68d885b5524dd1d408e8334b225c7d188490b813), (28, 0xb4accac6969ee6191a2c845f676dc06958a5bd544e51f410ea33cb42647f1904b0c015), (28, 0xb4acfad2999fa649262f851f9779c36a18d5c9574f12241ced348b72708219c4d0cc18), (28, 0xb4ac2a9e8c9c6578f22281dec745b666d805954a4bd153e8e0314aa23c7516c410980b), (28, 0xb4ac3aa28d9ca588f623821ed749b7671815994b4c1163ece1318ab240761704209c0c), (28, 0xb4ac6aae909d65b9022682df0755ba67d845a54e4cd193f8e4324ae24c79178450a80f), (28, 0xb4ac8ab6929de5d90a28835f275dbc685865ad504d51b400e632cb02547b180470b011), (28, 0xb4ac4aa68e9ce598fa24825ee74db86758259d4c4c5173f0e231cac24477174430a00d), (28, 0xb4abda8a879b2528e21d809e7731b16597b581454ad103d8db300a5228701583c08406), (28, 0xb4ac1a9a8b9c2568ee21819eb741b56697f591494b9143e4df310a923874168400940a), (28, 0xb4ac7ab2919da5c90627831f1759bb681855a94f4d11a3fce5328af2507a17c460ac10), (28, 0xb4abfa92899ba548e61f811e9739b36617d589474b1123dcdd308a7230721603e08c08), (27, 0x2d2b16aaa3e7496a3f8960a7bdd46e59e60d6853532460fd38cc82b4921e0440a40e), (28, 0xb4ac0a968a9be558ea20815ea73db46657e58d484b5133e0de30ca8234731643f09009), (28, 0xb4acdaca979f26291e2d849f7771c16998b5c1554e920414eb340b5268801944c0c416), (28, 0xb4abaa7e849a64f8d61a7fde4725ae64d78575424a10d3ccd82f4a221c6d14c3907803), (28, 0xb4ad1ada9ba026592e31859fb781c56a98f5d1594f924424ef350b9278841a44f0d41a), (28, 0xb4abba82859aa508da1b801e5729af65179579434a50e3d0d92f8a32206e1503a07c04), (28, 0xb4ac9aba939e25e90e29839f3761bd689875b1514d91c404e7330b12587c184480b412), (27, 0x2d2b42b5a6a7f92a30855fa77dc46a58e5cd584f523420ee34cb8274831a04e0d019), (28, 0xb4abca86869ae518de1c805e672db06557a57d444a90f3d4da2fca42246f1543b08005), (27, 0x2d2b3ab3a627d98e488ba137e1dd709a7631715593b485063b0d12d89b204660c817)],
  #[(28, 0xb4acbac2959ea609162b841f5769bf691895b9534e11e40ce9338b32607e18c4a0bc14), (27, 0x2ed13c4e1344c12c4a1244811c461144410c42104400fc3e0f43c0ec3a0e4380dc36), (28, 0xb52c3aa68f9d65c90a20819ec76dc169d8d5cd594d91d40cd82f8a4228711603607002), (28, 0xb4ecfada9a9ee6391e29841f4755bc681815a14c4b5153e4db308a621c6f1503607401), (27, 0x2e5aeea8a626b9664686a0a7ddcd6e9aa5f56a55d2b46d08358c32cc741843609813), (28, 0xb9ebaa96999fe508ee22859e6751bf6617b599514dd113f0eb2ecaf25481148360a815), (27, 0x2eab2ea1a4a6996e4389e0f795cc6d1a55fd705193b448fa388d32809e1b03609c18), (28, 0xb76bfad2919b6659021d855f272dc0675795c54b4a1203f4d7330a92187e164360b80b), (28, 0xb7ac1a8e979b2618ea2e81de9725bd67d895ad444d10e408ef320a12446b1a0360cc0c), (28, 0xb86bdaba8d9d2549162a825e877db5651785c9484bd0f424e62f0b62687a144360c00f), (27, 0x2e3b02a0a6e7a9621884df0741b06a18759d4749d1f3fce02f4b825c78158360c411), (28, 0xb7ebeac68c9e25d8da257f5f973db36997a5b54e4f5163c8ec310a52506d18c360d40d), (27, 0x2d8b12aca2e7c9121b80de275db66798f5b9564b10c3d4de318ae2587f19c3607806), (28, 0xb66b8a7e899da558fe2d851f5775c468977579454d5143ece4314ac264841883608007), (28, 0xb72c2a76939ce4f92226811fa781bb6598858d414e5183d0da340ab22c82180360bc0a), (28, 0xb8accab6829ba5f8f6217fdfb729c366d84571554e1173d8e3304b127473154360c810), (28, 0xb6ad0ac29699e518e224835ea721ae65d835a5494f91c414e1328aa2707d1983607c08), (27, 0x2e0b36a7a1e729364b8720e7c5de6e1926195d549213e0e9324a323872190360d00e), (28, 0xb6eceaaa869e6568ce2f82de7745ad69185585584c10d410dd350b022080174360b409), (28, 0xba2c9a928e9c2648de19831f6769b26717e5d14349919418e8300ad23c8314c360b016), (27, 0x2d5b46b3a567796a3c87e0178ddc6f9a96096453d2942ce7348b4234791703608403), (28, 0xbb2bcaae949be628e6307f9ed761af6857c595544c9223c4e5338a226c70168360a01a), (28, 0xb5ac5a9a909a2538d631849f371db16558e5bd534c513400ed344b22407517c3608c04), (28, 0xb92c7ad6889c6608d223845e4765ac6698c57d4d4f1103f8d931cb52307b1a43609012), (28, 0xbaec8abe849fa4e8fa1e815f8749c56458b5814a4a91a404df33ca72606e178360a419)],
  #[(28, 0xb5eb9a8a859f65e92a28821eb759b966576589424e91e41cea334b924c7716c3608805), (28, 0xba6c6aca839aa579262b809ee739b768d8a56d504b9243ccee2fca82487c15c360ac17), (28, 0xb9acaa7a8aa02529062c801ef74dc264d805b1404cd233dcdc32cb7224761943609414), (28, 0xbb4350d0330c8310c02f0b82d0b02b0a8290a0270982509023088210801f0781d0701b), (28, 0xb4ed0ad29b9f2619222a839f5759ba685825994d4b9133e8dc300a72206d1543706c02), (28, 0xb52c5aa28e9de5b90622815eb775c06998f5c9584e11c408da2f4a32307015c3806c01), (28, 0xb76c7a92999d65392e28809fa74db069581579564c90d414df2f0b12346b18c4106c13), (28, 0xb86c3a8a939ea5a8e61e83dee729c46697e575574f9153d4ec32ca12188017c4506c15), (28, 0xb7acda9a889be5291a1f84dec755ae6897a5b9504dd1a3d0d7350ad274771444206c18), (28, 0xb96cea828d9ee518fa2d7fdef781b267d8d5894f4f510400e92eca82586c1684906c0b), (28, 0xbaac8ac2869e24f9021b831f476db16657c591554bd213dcd631cb8248841484d06c0c), (28, 0xba2c4aba899ae569262c7f9f1749bf65d7958d594ed0b3f8e3334a521c751a04c06c11), (28, 0xbb2caa86909ba5591e23855e375dbd6518a5854a4991841cd8328b3238811584f06c0d), (27, 0x2d5b2eb6a62719763f86604799df705a3615675250e3c4ea330b7240731783906c06), (28, 0xb5ebba7a879fe6390e21835ed73dbb6797856d474f12040cef33cb223c791743b06c07), (28, 0xb9ac0abe839da658e225845e5725b869d76595514b119420ed304b02686f1704a06c0a), (27, 0x2e9ae6aba5e7e9423c8921079dd96cd9c6196f5012845109378d32908b1e06106c10), (27, 0x2d6b1aaaa2e6993a29859f772dac659895cd544d5173e0e8348b62507616c3a06c08), (28, 0xbaebaab6949ce648d22e80dea71db76a9805c1454d90f3fcdd310b424c7e1504e06c0e), (28, 0xb92beab29a9a2579161a821f6741be645835c5444cd223d8eb2f8ac278721804806c09), (27, 0x2e3b46a5a166d9823d899fd7e1de6d5955f56c53134431043b8c52888a1f44706c16), (28, 0xb62c1aa6919e66292a18801e8751bc66d8c5d1534a9123c8e430cab2707c1903c06c03), (28, 0xb7ec2a8e969aa5e90a2f829e2771b46618457d5249d233ecdb344a92607a14c4306c1a), (28, 0xb6accad6959b24d8de20825f2735ad64d7f5a14e4e924404e0318af26c821883e06c04), (28, 0xb6ebcace8f99e5f8ee1d851f0769b66498e5a9464e5163cce6308b92446e1943f06c12)],
  #[(28, 0xb82bdaca8ca02588ce27805f3721c3675885ad424b511418d9338ae264741604406c19), (28, 0xb66bfa76849d25c8ea2b849f9761c26a57b571434c11b3e4e2324aa25c7f1a43d06c05), (28, 0xb8ab8ac6929ca5491231819e4745af6a18b5a5414ad1e3f0e7320a6224831644606c17), (28, 0xb72c9a9e829f6598d63082de9731c5681775b5484a51f3f4e12fcb52547119c4006c14), (28, 0xbb6168561484e128461083e0e8360c82e0a8260881e068160480e02806007fdfe7f5fc), (27, 0x2d8b1aa5a367e97a46875fc791d06e1a06217056126438e332caa26c8418c3b08c02), (28, 0xb56ccaba999ca559021a7f1e7769c569d805ad4d49d123d4ee340b2250771683d07c01), (27, 0x2d4af29fa166e94a197f1e2751b7675865a54f4bd133e4ec33cb5278821a04a0b413), (28, 0xb8ed0a9e849b25f8fe287f1f7781b46517c5b94b4cd0b418ed310a42307c1744607415), (28, 0xbb2baab2959c2638e2317f1ee765b067d7d58d554c1233c8e6330a32647116c370a418), (27, 0x2d3afaa2a266a93e37861fc78ddf70daa62d6f5593747103394c92c0911d8400900b), (28, 0xb7ebdace8b9ea5c8d6247f1fb745b2695795b1504f1183c4eb30ca724c6f188380d00c), (27, 0x2e8b16afa1e6995e4a8b5fc7c9d36f5985e96455d39430ff384ce298881cc690700f), (28, 0xb96c1a7690a024e90e2a7f1ec775af6917e57d4c4a116414ea304af2487219c4e08411), (28, 0xb8ac9aaa8a9c6519261f7f1f871dc068581575464e914420ef2f8ae25c7a1483c0bc0d), (28, 0xb92caac68e9b65090a297f1ea749bb6a577589534c9213cce0350a026874154450cc06), (28, 0xb9ecdac2829a25d922277f1ef725b56a18a5cd434a9153f8dd318b923470184430b807), (28, 0xb66c4aca919fe618e61c7f1f0735ac665835b54a4e10d424e7344b72286c150420b00a), (28, 0xbaecea8e8c9d6608ee307f1e5739bc64d825c9414f9203e0d6334ad2407f1584808010), (28, 0xbaab8aa69a9be588d22c7f1f975db9655785a9514a524408e9300a922c80178410c808), (27, 0x2dcb0ea4a1a7799644885fc7d5d86b99163167539344450736cd32a0751943a0c00e), (28, 0xb5abbad2979da5a92e237f1e8755b668d7f571424d91f3dcda2eca526083198470a009), (28, 0xb76cba7a969ce4d8ea227f1f4759b366987585594ad22400e42fcb62746e1704407816), (28, 0xb6ec2aae9b9ae5491e207f1f3779c267976579494f51a3d8e831ca12547e15c4b09c03), (28, 0xba6c0ad6939e6538f61b7f1f1721ba6998d581444d51e3f4e2308b423c81144390941a)],
  #[(28, 0xb7ab9ada8f9e2648ce267f1ed771c465d7b5c5484b1173e8df2f4b32247b190490ac04), (27, 0x2daafea8a4a7d8fa2f7f1e676dbe66d8956d454b5193d0dc2f0a22387817c4c0d412), (28, 0xb9acfa82889f2598f22b7f1eb73db1649855d1544ed0f3ecd8320b12187d1803e0a819), (27, 0x2e1b22a6a0e6798a418b9fc7e9cc6fd9c6116851d1d410d9348ac2586d1644f09805), (28, 0xb82c7a86949ee56916257f1e9729c16598f599404c51b404d7314b82707914c3f08817), (28, 0xb5ed1ab6989d25b8da1e7f1f672dad6898e595524b9103f0de328ab21c6b1604d0c414), (27, 0x2ed92e4a9264891e469164490e42906408fe3e8f63c8ee3a8e6388de368d6348ce32), (28, 0xb6acaace999aa548ca2781ded72db16458658d4c4e11f420e4310ad258801a43908802), (28, 0xb5ac2ab28d9ba508ca2e83df9735ae6498b5b1594b9193f4ea338b82347b1743c08001), (28, 0xb92c8ada899be5e8ca24849e5769ad66d8a5754b4f5113fcda320b62287919c3709413), (28, 0xb52bea928799e4e8ca1b805e4759bc67d7f595484c5183ecee350b725c7e1844c0c815), (28, 0xb82bfac68b9fe5a8ca26801f571dc5671875a9444bd10414d8334b026c7315c4307418), (28, 0xb6ecdaa6859e2558ca31835e9741ac68d84581574c90f418dc34caf21c7f170380bc0b), (27, 0x2ebaeeaba56748ca2c811eb721b86a17e5c5464dd0d400db314b52507c1544f0700c), (28, 0xb4ebca82849a24d8ca1f80de7775c1695895b5514f92341ce331cab23c74164470ac0f), (27, 0x2d8b2eb4a227293e328c2097a9ca6f5a65ed5b53d33451043a0d12e46f160410a411), (27, 0x2e6b0eb2a4a6b982328760b7eddf6eda25f16850d2744d0237cbb2d09c1c85b0780d), (28, 0xbaab9aaa9b9c2598ca2d7f5fa755b764d795ad524a92240ce7304aa2308117c3f0c006), (28, 0xb96c7a9e839e6648ca20841e2761c065583591424ed0e3f0e6340a727476158450d407), (28, 0xb8ec5aba969f25d8ca1e7fdec731be6758c579404c1243e0e5308b324c831483b0cc0a), (28, 0xb5ec4a9a939b2578ca2a855e6779b269d815a5544a51b3c8dd2f4a0260841944409010), (27, 0x2e9af6a1a3e7698e328be057d9e06bd9a6016754d3a430d6324b12546d1a0420b808), (28, 0xb9ec9a7a989d6618ca18821f2745c46518f57d554b51a3cce2348a522c7d1684a08c0e), (28, 0xb7ec6a7e94a02538ca21831f875dbf6a5765c94d4ad153d0e1330a42446c1903e0c409), (28, 0xb56c1aa2869fa528ca25859f3739b468578571564e51e3f8e0328ac21871150490d016)],
  #[(27, 0x2deae2b5a3a7a996328a1fe7bddb70d965f570529163e4de2fcb22207a198480a803), (28, 0xb72cfab6979b6568ca1a845ee751c26657a5cd474991c3e8e92f0ae2406e188460841a), (27, 0x2e2aeaa3a6a7d9723288e0e7c1d36cda4621745253542cf535ccf2a09a1c04d09804), (28, 0xbb2cca8a8c9ce518ca2b84df1771b567977599584a11d3dced30ca62786b1783a0b012), (28, 0xb86c0a76919ee5b8ca19851f7765b966182585504d9213d8ef318a22247518c4007c19), (28, 0xb76ceabe829c6588ca29819e373dba65d8e5b9454d112424eb32ca32488214c4b0a005), (28, 0xb66d1ac28a9a65f8ca22829e8749b06818d5bd4e4b1203c4d9300a1238771804e0b417), (28, 0xba2d0a96909de628ca1c809f4725b66a985589414f117404ec2f8a9264781443d09c14), (28, 0xbb69ba6a99a6297a5a95a5293a4a91a428fa3a8da328ba2a89a2287a1a85a1283a0a81), (28, 0xb66bca8e819c6599023183df6779bf69978589404b5183fcdf318b02747c1983a08402), (28, 0xb5ebea86819e66591a2481df0749b56857b579414d923418e9348b52487317c3e07801), (28, 0xb72cba9a819f2588de2f835e8739c467d765b14a4a1213f0e32f8b4250701a43f07413), (28, 0xba6c7ace819ae5592a2980def731b86918b5714e4bd223d0ef2f4a92407d160370b015), (28, 0xb52b8a7a819aa518d61e811e7741b6665825a14b4d11b3f8e8338b1268811904e0d418), (27, 0x2e6b06b0a067799223849e6729b96957758d524ad1a424ee308ae26c6d174480700b), (28, 0xb4eb9a76819ba538e21c801e4769be6898f5cd574ed20410e0310a82547a178440a00c), (28, 0xb8aceab2819b65e8fe20805fa725c56698656d544dd163dce2300b327075150380c40f), (28, 0xb82d0aaa819d6528da2e851eb761bb66d7d5bd48499243d4eb31ca62606c170390b811), (28, 0xb56bfaae819a6619162884dea751ad65588581594f1153ecd6304a325883194400ac0d), (28, 0xb9eccabe8199e5c91e267f9ee72db46a98c5c9424a514400dc320b823c7218c420b406), (27, 0x2ecb12b6a067e97e4186a067a5c86c5a961d5f5413a464f83b0bb2ac881f8410c007), (28, 0xbaac3ad2819d24d8f219859f874daf681845b9444f51c3ccdd30cb22647b1584c0880a), (27, 0x2dbb26a2a06809763e86e117b5d56c19860d7054d2e42d02360c52d8821643d0d010), (27, 0x2e5b22a5a067a8ce21839e3765c164d81595434e50f3f4e4344a52787715c460cc08), (28, 0xb6ac2a82819da608ea2a809f775dc36717a5c5584c5123c4e733cb921c71148450940e)],
  #[(28, 0xba2baaca819e2548f630829ec759c06498959d564a9103e4ed32ca022c791884f07c09), (27, 0x2ebb16b5a067b93e3989e087d5cf709a35e5695452745ce6350a42386b19c3c09816), (28, 0xb86c6a9e819a26390a2c7f5fb735bd67585599454b11e414da34cad25c6e1684d09003), (28, 0xb62bbac6819b25b8ee2d831f377dac65d805754c4c11d41cd72fca7234781804a0c81a), (27, 0x2ddb36aea067096a348ae05789d16f1966356d51d33445083a8ca288912105509c04), (27, 0x2e3af6ada066f94249896157d1dd6e9915fd7453d0d40ce1340a12247f16c4308c12), (28, 0xb5acaa92819f65690e227fdf2771b76a17c5a94d4f90e3c8de324ac2286f1444b0bc19), (28, 0xb7ed1aa6819ca579221d841e571dae6797e585554d51f404e52f0b7230741a0490a805), (28, 0xb92c0a7e819ce6292e1f82df976db26518e5ad494e10c3e8db334af218761843b0a417), (28, 0xb7acfaa2819fe4e91218825f1781b369d8a591464c9133d8d9330aa24c8014c4708014), (27, 0x2ed4f93d4f13b4e9394e1374d9354d1334c9314c12f4b92d4b12b4a9294a12749925), (28, 0xb56cdabe9a9ce569061b7f5e8761c36957e5a54b495103ccef344b32547816c3e08002), (28, 0xb62c8a9e8fa02609221f7f9e673db767d875bd574950d3d8e2328a9268831883a08801), (28, 0xb4ec6ab6919ca5a8fa2081deb731b365d7857d434950c3c4ed350b826481194480bc13), (28, 0xba2cba8e8d9be658da1882df8765b1679805cd424951b414e7308ac23882154380ac15), (28, 0xb7ec0a92979ae5f90230821e3775b56598557553495243f0dc33caa2587b1504407018), (27, 0x2d4b32b2a627e92e2983df5725af6557b585474950b3c8e131cad24c7a1803f0940b), (28, 0xbb2c9a82929b65791a25851e2759bf64d8c5814949517424da324b2234801604e0740c), (28, 0xb8ec1a86999e2598e619845f1745ae6a5885a14549520400de2f8b92607615c370c80f), (28, 0xb76bca968e9aa63916237fdf7721c5689765914e4951d3e8dd320b722c7f17c3c0d011), (28, 0xba6baaa2889ee4d90a21849fa72db66a1835b14849512418e5334a1220841784a0840d), (28, 0xb6ebfa7a959da5892a2e829e4729b26858a5b54c4951c3e0df340a4278751444d0a806), (28, 0xb86d0ac6859c24f92622805f075dad69d895c1404951a3f4db30cb1240721a4490a007), (28, 0xb5ecaaaa8c99e538ea1a841fb76dc46618b59d4f4950f3f8d7300a326c7c19c4709c0a), (27, 0x2e0b3ea9a0e77952358b6167a9da6e99a5f1715292548cf43a8c6294971ac3b0b410)],
  #[(27, 0x2deb1e9fa4e74976378c6007d1d26d1926095b5612547d073acc12b88a1f85a09808), (28, 0xb9ac4ace909a65e8ce1e831f9781bc68d7d599444951440ce02f0b5274701644b07c0e), (27, 0x2daae6a6a127196e448b20e7a5d46edaa6355e55525458ee338b62186f158430b009), (28, 0xb96beaba9b9ba5c8ee2f809f271db8665775b95449515408d934cab22479198390a416), (28, 0xb92bba768b9f6648fe27855e7739b0699845955949513404e932ca62447d148420c003), (28, 0xb8abdad2869d64e91e2b835ef735be6718e58d514950e3fcec314a023077190400781a), (27, 0x2eab3aa2a2a7f98a24811ec779bd6458f5714d495193ece62fcb421c7418c460b804), (27, 0x2d6ae2b0a1e799863c89a05795df7099d6056254125488f538cc42bc7114c4f0c412), (28, 0xb72d1ab2969b2558d21c84ded74dc166d795c9464951e3e4e82ecb02486d1844508c19), (28, 0xb9ec5aae899ea528f62a80df6771ac6817f5ad4149521420d8330a82706e174410d405), (28, 0xbaec3ada829f2508e228825f3741c06917a5a952495183dce4348a223c6c1a03d09017), (28, 0xb66c2ad6949a25190e1d819ee755b9651865d15649511410d62f4a7250731704c0cc14), (28, 0xbb559561575595555153549515414f5394d5314b52949521475194551143509415013f), (28, 0xb5ebfa7e829ea6491e25815f174db667d7c57d3f4dd24410e734cb6240741803c07c02), (28, 0xb66bba8a839c25890a30839f8781be6957a5853f4bd173f8de320af2707e1943908c01), (27, 0x2e6b269da327f952408b9ff7b9d2705955fd6e4fd35488db328b9220781903809013), (27, 0x2e2ae6b2a427394a458be07795cf6c1a96316a4fd1c3f4e8318a721c841684707015), (28, 0xb4ec5aa68d9c6568ea28831f072daf64d7756d3f4b1113d8ec340b42607d1844f0d018), (28, 0xb72c0a7a949d25091a27809fb779bc65d895913f4e9163d4d8344ac23083178370b40b), (28, 0xb52d0ada999e66090e2d84df6735b3659765713f4a50f3cce532cae23875164430a40c), (28, 0xba6b8ab696a024f8ee2383de9761b2679855c53f4a913420e0348a32287718c4c0740f), (28, 0xbaecca928a9da5e8f2317f5e6731ba651835cd3f4f1213e4d7338ab2448015c4907811), (28, 0xb62bdabe9b9a25a8de22851ed76dae691845893f4ed1b3e0ee330b522c6b150460940d), (28, 0xb86cface849be5192e21801f2759ac699885bd3f49d193f0dd314b3248711a04809c06), (28, 0xb7ebcaba929b24e92a26849ea765c36818f59d3f4b90d3dce92f8ad218811704b09807)],
  #[(28, 0xb7acbaae869aa5990629855e471db966d8d5993f4f90c418e633ca5234721883d0c40a), (28, 0xb92cdaaa959ae5b8e618819f475dc56757b5b13f4e50e3eced2f0a823c6d1984e08810), (28, 0xb76c2aa2859f25f8d61c845ef77dbf6457e5ad3f4d9143c8e2350a626c791584d0ac08), (28, 0xb5acea869a9fa5d8f61f825e2769bb665795953f4ad1d414dc2f4a12647c1a4400a80e), (28, 0xb8ec4ac2989ee5c8d21d805eb739bd6718b5753f4c9233e8e4304b2254821443a0d409), (28, 0xb82c6a82939f655912247f9e8725c06618e5a13f4c11a40cd6310b72787b1544108416), (27, 0x2e7b0eaca1e7894e3e8ae047dddd6b5a1601694fd2647d09364cd2a49d1bc3f0cc03), (28, 0xb96caad2899de578e21e82dfa751b5649875c13f4b51e3c4ef31ca42507f14c420c804), (28, 0xba2d1a9a919d6638ce1a80df5729b46a1865813f4f518408ea2fcaa268761483e0a012), (28, 0xb6ac7a8e8f9ca629261b859e3741c26897d5b53f4a115400da300a024c731744a0c019), (27, 0x2ecafaa5a5e699363f8b20d7cdd16dda7609744fd38440f437cc22e07a19c450b805), (28, 0xb6ec8ad68b9b6618da19841ec771b86a97858d3f4cd1241ce12ecb125c7017c4408017), (28, 0xbaac1ac6889ba6592220829e7721c468d815c93f4c50b3fceb324a22586e16c3b0b014), (28, 0xbb5aa6a5a869da6695a468da2685a067d9e6759c66d9a6659865d966559464d9264590), (27, 0x2d6b02ada3a6c946338b2107e9ce6bd906316d55d2f468fb3accc2e48e1e43d07802), (28, 0xb6ac9aca9b9a6538d226819ef729b3641855954b4dd2141ce630cac2607f1a03b08401), (28, 0xb6ebaac68d9a2608f21e855f1761b46418f5ad474e9173d0e4300b72486f1984007013), (27, 0x2d3b0aa6a2a7797240896097b5c86b1905f5615152a438f33a4cd2c49e20c670c415), (28, 0xbaec7aba86a024d8f61d81df7751c46418a589494a51940cde344a625c6d180380a018), (28, 0xb92bdaae9999e569121c829f873dbd641825c1434d5243dcea2f4ab2747117c4a0740b), (28, 0xb82cea96889ce4e9261a83df277db964184579534b11f3e4e7328a423c70194370d40c), (27, 0x2d4b2ab0a4e7c98e468c2167e5c76b5905e55f509123d8df314a824478170460b00f), (28, 0xb56b8a8a919e25091e2182df6725b76418d5b9464c5233e0da2f0a726c7d1a44409811), (27, 0x2dcb16a3a167690e207f9f4769b06418b599504cd10424dd348aa21874190390c80d), (28, 0xb7ac8a82949ca5b8d62f805f574db5641835715949920420ec308af22c7c16c4b09006)],
  #[(28, 0xb76c1aaa849ee5e8de1b84dee779be641805a9414e1133c4e134ca52687b1604f0a807), (28, 0xba2bbace829e6528fa31821ea75dc1641875a1544a1113e8ee324a12307a18c4d0800a), (28, 0xb66c6aa2969b66492228801e3745b16417f59d514f51d3d4ef338b521c721443f0a410), (28, 0xb8ac4a9e959aa658ee19849e8775bb6417a5814d4b522410d832cb824c6b1844909c08), (28, 0xb86bcada979fe578da27815e476dba641775b1564c10b400e8304a9270771583e0bc0e), (28, 0xbb2cfa768f9ea5d92a22809e5735c5641785a5524d114418d731cb4258761544c08c09), (28, 0xb62b9a7e989be5490a2b845f0731c364181591444f918404dc2eca3250751744e0b816), (28, 0xbaacda928c9fa618e22380deb781bf6418e56d4c49d1b3f4e52f8b622473188450b403), (27, 0x2e6b42a1a267d96a3a8a5fd7b1d06c9906197255539434fc364c62c87e1783c0ac1a), (28, 0xba6d1abe8b9ba5991618835e6759c26417c575584d9163f8db340ad2646c164410cc04), (28, 0xb7ec3a7a9a9c2628fe2a7fde972db86417b5bd4a4ed1e3fcd6350ae2348215c4707c12), (28, 0xb9ebeaa6929d25f8e62e839e7755c06417658d4f4f10c414e02fcb32408414c3a09419), (27, 0x2e5b2eb5a1e759561f831fb749b6641885c5404b91c3c8ed320a225480150430c005), (27, 0x2d7b32b4a426b962418b604789d96b9906257452132454e2310b02286e148480d017), (28, 0xb8ebfab2839c64f92e24851f3771bc6417e5cd4e4ad0f408e333ca0220811684208814), (28, 0xbb5e077dde775dc76dda765d875dd6755d474dd2745d073dce735cc72dca725c871dc6), (28, 0xb92cfa8a909e64d8ee2e805ef719b46897959d554b11b424e133ca22508315c410bc02), (28, 0xb6ec3a7e969c64e9162780dfa719bd6657d5d1504a5203f0ed324a526c781544909401), (28, 0xb62cea7a849de558e626841f6719b16a17a599494d9243f4d9304a02447a16c4c0d013), (28, 0xb96bdac29a9b65b8ea31811f1719b766d765b55649d14404d8348ad2207b1943b0a015), (28, 0xba6c1ada949ea548fa1c7f5f2719bb69d8e585424cd1c3ece3300b52347f1483a09818), (28, 0xb56c7a76879f25e8da2c819f0719ae6717c5c9534b517420dd2fca127881188470a40b), (28, 0xb8acbaa68c9c25092e1e7f9f7719c26818357d454e51341cee2f4b0258791443e0b80c), (28, 0xb76baa9a8f9ae6190e24801f8719c368d775954f4991e3e0db318b8230801803d0d40f), (27, 0x2d4b26afa567b98a488be157edc66b1925e15e5112b444f7378c42a8901dc450ac11)],
  #[(28, 0xbaebcab2939ca658ce2d809ec719b96a57f5bd474e10e3f8dc30cb62547d14c4d0740d), (27, 0x2dab46aea5e6893e2582deb719af661815a94a4f11d418e232ca82747e1903708006), (28, 0xb8eb9a9291a02578d629825f9719c16858458d584dd103d4d6320b42386e1984a09c07), (28, 0xb9ec8a8e8e9ba5a9121d84df3719ba6958556d484e9223c8e9314a421c761a44e07c0a), (28, 0xb9abfad6869be638fe22839e2719b565d8b5ad574c51f3cce82f8ab24c6c18c4f08410), (28, 0xbb2c5ad2829fe6090a1b81de7719b26a9885754e4ed1a3e4ea2f0ac2247c1703f0c408), (28, 0xb66ccaae8d9f65392619835e5719b6659875914c4a923408eb350b32186d160460900e), (28, 0xb7acaab6859a6589022b851e6719b86698f5a1414f50b414e5344a723c711843c0c009), (28, 0xb4ec0a9e8b9d65d90623829ee719ad6457b589464a10f3d0e7338b2270841a04b0c816), (28, 0xb5ac4a969299e528de30845f5719b36518d5c5524c1153fcef340b1248741783808803), (28, 0xb82beace8a9fa598d2287fdf4719c4679895a5434b912410da330af26875158420701a), (28, 0xb7ed0aa2839d25691e1f83de4719b067580581544d12140ce42ecb922c7319c480b004), (28, 0xbaac2aca899b26491a21821e8719c5691825cd404c90c400ec328a325c6f164390a812), (27, 0x2e8ae2a0a627397e38882167b5c66f1a66296c5352f434d734cae2607217c400cc05), (28, 0xb72bbaaa889e25c92a2a815e3719bf655865c14b4f9193d8e0308b72646b1684307817), (27, 0x2e1b36a1a6e6a8f21a831ea719c067d8c571514d5163c4df334a6228821744408c14), (28, 0xbb5745cd725c5705bd6e5b56c5ad6a5a56859d665956458d625856057d5e5755c56d5a), (28, 0xb9ab8a9e939ba5b92a1a825f8771b067189569494f111400e5350a52487f1503f0b802), (28, 0xb72b9abe8a9aa618fe1d859f175db26a17f569534c10f414ec31ca2274791604809801), (28, 0xbaebfa96969e25790618805fb755af6598e5694d4ed1441ce9318a126871174390b013), (27, 0x2dfb26ada1a688e22d815f0779bb68d82569594a1123e4d9320b326c761444108815), (28, 0xb76c3a828c9e64f91e2c829e6769ac6a586569484b90c404ef304ac24c701984608c18), (28, 0xb82bbaba909be5f9221980dee76db364d83569584d11e3ecdf348a02546f1a43c0c40b), (27, 0x2e5b3ea4a527194a4289a157a1d06b59e62d5a5453842cf8388bf2e4991b45f07c0c), (28, 0xbb2c0aca8899e5a8d628839f6749c266d8f5694c4ad0e40cdd34ca925082148490800f)],
  #[(27, 0x2e2b36aba0e6c9823e88a007e5cb711996155a55936460e1308b22787414c370c011), (28, 0xb52d1ad29a9ea5e9122e845f7739b165d77569404a90d3d0e6324af23c731684409c0d), (28, 0xb5ebaa76899fa6291620831ef745ba6757a569464f91f408ee344b12387b1703a07406), (28, 0xb7ac6a86959ce5c8da307fdf3751b6645815695749d21424ea300b02307d1644c09407), (28, 0xb5abcad6989de58926247f5e9759b469180569434dd203d8d82f0a625884190450a40a), (28, 0xb62caada879d2518d22f821ec725bf6957d5694e4d513418e7340b82186e15c400a010), (28, 0xba2c1ab29b9f64d9021e841e473dc36517b569504c91d420da314b42406c194430b408), (27, 0x2dbb42a6a4a7b9422b81de374dc56997e569424b1223f8d6330ab2287a1883b0c80e), (28, 0xb9ec7a8a8d9b65990e1f849f5721bc69d845694a4e5243c4e8310a3224781a04d07809), (28, 0xba6c8ac6829a65692e2a811ed735b96898c5694f4b5233d4ed2f8aa2447e158380a816), (28, 0xb66bda7a859ca5d8ee2984dfa765c06a97c569444c5193e8e3328a82608019c3e07003), (27, 0x2d3b12a8a3e709563c89e0b7c9ca6b9955d95a505103dceb33cb625c7c18c4e0cc1a), (28, 0xb8ecbace8e9da4e91a1c819e7761b766178569554f5153f4dc334ae2706b1804f09004), (27, 0x2e1b3a9fa666b9963a86e0d7adc7705a06295a5493345cf2380ce29c8b20c4208412), (28, 0xb92c5ac2979d6548de2183de2781b868587569454a516410d730cb721c8116c3d0ac19), (28, 0xbaacca8e8ba02638e625809ea77dbe6498d5694b4991a3f0e42f4b522075184470bc05), (27, 0x2d5b0aa9a127f94e3388e147d1cc6d59f5e55a5513a470ff378cb2b4721544a0d417), (28, 0xb6abeaaa919f2648f6317f9e5775bd66988569474bd1b3ccdb2eca4234771784b0d014), (28, 0xbb4b92e0b72d8b52d0b32c8b12c0af2b8ad2b0ab2a8a92a0a7298a5290a3288a12809f), (28, 0xb96c5aca849ca638da24845e675dc4659845d1464d1223dce03349f2347e144400b402), (28, 0xb76d0ab6879fa5c8e63182de8771b964d8a59d444ed163d0e83149f258741484a09001), (28, 0xb8ebeaae829c25192a23859f576dbb649805c9504b10e404e23449f21c801644408413), (28, 0xb66cfaba8b9aa608ce20821e974dae6858e5c14f4ad213c8da3049f23c781784f0b815), (28, 0xb6ac6a8a8e9d26192e1a855e273dc16917c5b1414a9143fcd93089f25475170490c818), (28, 0xba2bcac6839ea538fe2f825eb755c264588599554a5123e0ef3289f2287b1844e0780b)],
  #[(27, 0x2d6b329fa6e7f96e3e8760a78dd86f19a5e9635011e418dd2f89f2687d19c410ac0c), (28, 0xb5ec3a96959ba568d229851e5781b1699835ad564a11a3c4dc2fc9f25c83190430980f), (27, 0x2e7b46a1a326f9923586e067e9cd6e1a36256253530470f6390cf27c861e86507411), (28, 0xb7ac2a92989b6628ee2c815e7729be681875a5424d50f40ced3189f2486c1a4370d00d), (28, 0xb52c1a9e8a9ce5a8f627835f0765bf6898b5c5544f52441cd62f09f2206f14c3d08c06), (28, 0xb72cead69099e548f225801f7741b76957b575594b50c408e53309f260771544d0b007), (28, 0xb82baac2929c65e91e18809ed775b265582571574cd1d3f4de3509f2506e1a03e0c00a), (28, 0xb7eb8ad28f9ee598ea1c80df3749ad6518c591474dd19414ee32c9f2787016c390bc10), (28, 0xb92c9ace8d9b24f9062b7f9ec751ba6a176585524c5203d4df34c9f26473150470d408), (28, 0xba6bbaa6899f24e9022284dfb725b46a5815b54949910410e63389f2248217c480880e), (28, 0xb56c8a7a889f65f8de2d81df171daf6757d5cd514b918424db2f49f2707f18c4509c09), (27, 0x2e1b12a3a52789623887e107bdcb7159b5fd5e5613c44cf33a8c927c811804607016), (27, 0x2d3b2eafa4e809262e849f6745b5665865a94e4c9173ecd72ec9f230711583b07c03), (28, 0xbaacaa82919ae5d91626839e4739b669d7e5bd454e9113e4e13489f2746b174380a41a), (27, 0x2dbb02aca666994a48885fd7d1df7019c5dd5f5293e46ce93209f24c7c1604c0a004), (27, 0x2d8b369da1a7695e2883df8721b36a9795a1484e1233f0d83009f240791684b0cc12), (28, 0xb8abfada859de4d91a2a831ee731bd6798d5955349d0d3f8eb3109f22c761983f08019), (28, 0xb9ac7aaa969a25091230811f2769c367d785814c4d90b3e8ec30c9f2388415c420c405), (28, 0xbb2b9aa29a9d66590e1e805ea779ac661855b9434bd1f400e33409f2446d1883c09417), (27, 0x2ebaf6a6a5e7995642865ff7e5d66c19763d5b52d394550839cc727c9b1c83a0a814), (28, 0xbb4d434cd2344d033cce334cc32cca324c831cc6314c430cc2304c02fcbe2f4bc2ecba), (27, 0x2eaaeeaca5277982378a5ff7c1d1709986296052114414ed2e8ab218771a0440d402), (27, 0x2daaf6a9a427b9963f8c1fd791dc6fd9961d5c5192e468f5374ba28c8f1d8600cc13), (28, 0xb62b8a86979c6539062a84df2739c56498358d434f51740cdb2e8a224c741704d0b415), (28, 0xb72d0aae989ba578ce1b849ef749c0669785d14549d1d3e0e72e8af2446f18c4708818)],
  #[(27, 0x2d6aeab6a5a759664a895fe79dd76d5a25f95b51138484d92e8a725c821944609c0b), (28, 0xb9ac5ac6919aa5f8d21f835fa779ba6917b59d4249915404de2e8b6278711684c0800c), (28, 0xb56b9a8e929e65192222831f7729b86458e5b1474c9243e4d82e8a52647e19c420900f), (28, 0xb92ceaa2939a65c8e21981df5755c36797c5b5404e90f3f0ee2e8a92346e1904f08c11), (28, 0xb5ec0ac28d9c24e8e62f801f3731c16a9865c54d4d10b3ccda2e8a62747f188410a80d), (28, 0xbb2c3ad683a025e9021c815e871db36a1895794f4e51b3e8eb2e8ad21c7d174400c806), (28, 0xb52c2a968b9d2588fa2882df1769bd68d8c5bd554f922420d72e8a02246d1503e08407), (28, 0xb96cda7e8f9f6508f62c805ee77db16858f5854e4f1123fce82e8aa2606b164480740a), (28, 0xb86beabe8e9ca5290e2b829e9781b6655795cd494b50d41ce42e8b426c7b148370c410), (28, 0xb82cbab6849e2628f21d821e2735b069d775c94c4dd183f8ef2e8a82208317c4b09408), (27, 0x2e3b1a9da226b8ee31841ed759ad6958d5ad4a4a51c3dcec2e8ac2687314c3c0b80e), (28, 0xb8ad1a828999e6190a27825f4761b9659805b9574a1193c8df2e8b52408115c3b0d009), (28, 0xb6ec7ad28a9b2638d61883deb76db76a57a595414d511424e32e8b3258721784307c16), (28, 0xb7ecfaaa829ce5591a1e839e6721af6717f589564cd20408e62e8b8228751a44a0ac03), (28, 0xb66c9a9a999ea4d8da23811ea725bc6758b5a9584ed0c3d8dc2e8a42487916c490c01a), (28, 0xbaec1aca879be5d9121a851e372db268176599594bd23410e22e8b123078198450bc04), (28, 0xba6c4a92859a25b91e2e859ec73dc464d885914b4ad1f3c4e92e8b02707a1543d0a412), (28, 0xba2cca7a869b65a91624819f9775ac67d815c1524b1133d0e52e8b92547c1583909819), (28, 0xb4ecaaba959fe6492e2d845f8741b466d855a5504c5163f4d62e8a122c701603a07805), (28, 0xb9ebca9e9b9fa4f8ea21855e574dbe65d7d5a1534d9103ecea2e8ae25080144380b017), (28, 0xb76c8a8a9a9da549262680dfb751ae6998257d544c10e418e02e8b22386c1843f07014), (28, 0xbb52448d224852047d1e4751c46d1a4651845d164551444d124451043d0e4350c42d0a), (28, 0xbb2c8aba859ee538f218829f9725bb6917f5c5454f90a3f0e82fcae23073194420d002), (28, 0xb7ecda96899d65191219855ed731c2669895a9424c50a424e0304b42207c1804d0a401), (27, 0x2eab02b3a1e6d91e22825e971dc3689835d1414c10a3f8ea32ca42606d1683a0ac13)],
  #[(27, 0x2e4b06a0a0a7498e498760c7e9dc6cd9563d6952936428f8370ce2c0771883909c15), (27, 0x2d9b2aa7a6a7893a37892027adca6e99e6316b56539428dd2eca22407a1644a0c418), (28, 0xb7ac9ab2849ae5a90a2a859e5721b76658e59d404f10a410e4340a62387018c3e0c80b), (27, 0x2d7b0aafa3e6f936317fdf5739c06a5855c14c4cd0a3d4d92f0a527081184400b00c), (28, 0xb6ecba92839fe5c8f61a84def75daf65d825bd524b50a404da310b52188416c3c0cc0f), (27, 0x2daaea9ea2e7995e4087e117cde06e5a062d7250d0a3ecec34cb32286b1543f0a011), (28, 0xb86bbad6969fa568d62681de6775bc649765b9554c90a3fce7300a8278761603d0b80d), (28, 0xba6bea7e8d9de618ce30819f7779b066d7e5a1514ed0a3dcd7328b224c6e1a4430bc06), (28, 0xb62c5ab68c9f6659161c811e3755b46718d5b1544ad0a3ccdf31caf25c801a03707c07), (28, 0xb52ceac697a026492a2b839f472dae6517d5814649d0a3c4e3318ac2547917c410900a), (28, 0xba2c3ac2889aa5592e2e7f5f0751be65978595584e90a400e2330a72247419c4b07410), (28, 0xb72ccada919a2528ea23805f8745b86997c579574b90a40ce6334a02587814c4e0a808), (28, 0xb96d1a8e939c25490628851e773dac6758a571534dd0a3e8e12f8b826c6f1784c0780e), (27, 0x2ebae2a8a6e6c98a368a60d7b9da6d5a56215f53d2c428fd360c92dc9d1d45208809), (28, 0xb5abda76959c65f91a1b82dea74dc469d86599474a90a41ce5320a921c6c15c480d416), (28, 0xb8abca8a999f25b8d225841f2749b268d875cd484d10a3d0d6344aa264721744f09403), (28, 0xb9ebfaaa909ca608e22c83de8759c164577591504f50a418de2f4b1244821503b0981a), (28, 0xb9ac6aa69899e4f90e2f80df1765c56857a5894b4e10a3e4eb314a123483158440c004), (28, 0xb82b9ad28e9a65d8e620849fb741bf67d80585564a50a420db33cab2487d1444608012), (28, 0xb76c4a868a9ea509222d821e4761ad6a98456d494bd0a408ed308ad250711904708419), (27, 0x2d5b42b2a52769663b87a00789db6f5a86056353928428f63a4d42d88f1ec3808c05), (28, 0xb8ecfa9a869ba5e8fa277f9f677db664d7b5b54d4d50a414ef30ca322c7e1704507017), (28, 0xb4ec7aae929ce588fe21815ec735b166179575444990a3c8ee348b92687f198490b414), (28, 0xbb5c5711c3709c1701bf6f9bd6f1bb6e9b96e1b76d9b56d1b36c9b16c1af6b9ad6b1ab), (28, 0xbaec9a869199e5892e22849e777dab6797d591544cd1e3d0ec304a821c7b188430cc02)],
  #[(28, 0xb82c0a8e989a2648fa2a835e4751ab6a5795b94e4e5143dce52fcb12288016c4f09c01), (28, 0xb8ac2ac28ea02568da2d80de3759ab69d7b5a1444f11f3e0e634ca22187c1784208c13), (28, 0xb7abbabe929d64f8f61c841f9741ab675775d14d4e9233c4dd328b62587515c3f08415), (27, 0x2e8b3a9da166c9664488e057eddc6ada160d6f545153cce42f0b82507e1603b09418), (27, 0x2e9b2aa6a6e73982398a201789dd6ada05e17351930465013acc8294731904d07c0b), (28, 0xb8ec7a7a899a6658f22f839ee75dab6998e5a5484a91d3d8ea2ecad26c741503d0bc0c), (28, 0xbaabfa9e979ee529261e819ed769ab6a97659d584d5183c8d9344af2347d154480780f), (28, 0xb7eb9ad68d9f25a8ee1a811f474dab6558a595454e11a418ef324a0270711643a0b411), (28, 0xb96d0a8a959be5390227859e9745ab6718c56d524d90c3e4e32f4b72686e1804b0800d), (28, 0xb9abca929a9d2559221881df3735ab6698d5c1504a117410e1334a326079148460d406), (28, 0xb5ac8aa68a9ae4d8e22b855f6729ab661885c9564d1163e8e7350b524c781683907407), (27, 0x2dbb32a8a127a95e348c20c7a1cf6ada261962565314390536cd22b889204370b80a), (27, 0x2d4b2eaea527d986478c6147e9c86ad915e95d50d2c440e030ca924876174470a810), (28, 0xb86d1aca869c65092a207fdf1755ab695875c5414991b3ecdc310b22447019c4a0a408), (28, 0xb56bdab2829aa6290e26845eb749ab64d89585574f5133f0d7308a425c84198410b00e), (27, 0x2d9b0eb1a427e98e1b7f9f2731ab66d825b1494dd0f420e9340b92306b14c440ac09), (27, 0x2ecae2aaa66779161d801ec781ab65d845b5424b9213fce233ca12406f1843e09016), (27, 0x2dcafaa0a3e7f97a418660f7a9cb6ada46056b5552b490fe3b4c529c8e1fc510a003), (28, 0xb76c5a7e8b9e25191a2e825e5765ab6a1855714a4b50b40cee300ab25472194450881a), (28, 0xb9ec4ab6889e6548fe29809f876dab67d7e5a94049d2041cda338aa2786d170400d004), (28, 0xb5ecfaae969ca5c8de1f7f5f7725ab68d8f58d534bd113f4df32cac2206c1584e0c812), (28, 0xb62baace839ba5d8ea2c82df5779ab6597f57d4b4c91c424d62f8a623c7717c490c419), (28, 0xb6acdada939b64e8d621829f0739ab651805994f4ed22408de31cb02648318c3c07005), (28, 0xb4ec1a968c9da5b90a24821ef71dab6497c581474a50d3d4e8330b3274821a44c0c017), (28, 0xb92c6ad2879c25f8ce2584de6761ab6658b5794c4f912400d8318b422c7a1a03809814)],
  #[(28, 0xbb4ef3b8ed3b0eb3a8e93a0e7398e5390e3388e1380df378dd370db368d9360d7358d5), (28, 0xb9ec2ada869a65592630801eb765b2675835b9474ad16404d5324b42686b17c470c802), (28, 0xb86caaa6889b25e8f625811f5745b06a98e591434a1223e0d533cae2546c1984c0ac01), (27, 0x2d9b06b4a4e679424587e057b5d76e193615735552744106354bf298931d44b0d413), (28, 0xb82c8a7e959f25790e237f5e772dc265d8d59d414c919408d530cb92747a1504008c15), (28, 0xb62bcaca829b65c8f22e835f4781ad6617e5794d4c51e420d52f4a523876178480c018), (28, 0xb5ecbaa28a9a2548ee1b839f9771c56598c5a1504990d3fcd5304a42647d1a0450a00b), (28, 0xb56beab6839ae6391227849ec74dac65187589584f9143f4d5300a2260821903f0a80c), (28, 0xbaecda8a8b9de5f8ea2f7f9e4735bb655815d1404f51f3e8d5330ac248811604a07c0f), (28, 0xb72c6ace9a9c64d8e62d829e576db56718f581424dd133c8d5328b12247e1743d0cc11), (27, 0x2dbb3ea5a467d93e388aa06789d2711a56015c51124400d5338ad230791843a0c40d), (28, 0xb8eb8a8e909fe568de2b821fb721c068186595574d9123d0d531cb62346d194490a406), (28, 0xba6bfa828e9d6628d23181df877dae6657f599524e50b3d8d532cb32506f19c440b407), (27, 0x2ecb429ea367896e4b88203799ce70d915e56a54d3545504354c82d4971dc530840a), (27, 0x2d6b46b1a127390219809ef741bd6857657d484ed1140cd5308a3270801884209810), (28, 0xb52c0a9a8c9ca598fe26831f2761be6918a5c1564f123424d52eca121c6e1543c08808), (27, 0x2eab1eafa167a9464286a0b7cddd6cd9b5ed635512e480d5318b7244831444f0740e), (27, 0x2ddaf6b5a4a6e9924187a167c1c97059e5e96f53129484fb354cd2a87c168370bc09), (28, 0xb9accab28f9e64e8da28855e9755bf6a182575454bd1c3c4d5344a822c741a43b09c16), (27, 0x2e8ae6a1a5a7498221851ee71dba69d8b5b54b4b50e3dcd5350af25870180410d003), (28, 0xb92c3aba989da528d622841e3779b967d8856d464a917414d5310b82207f1643e0b01a), (28, 0xb4ec9ac2949fa6592a2c84df773db6669845ad4f4c1183f0d52f0a02287215c3908004), (28, 0xb96baaaa979aa589221c825f6731bc6a57c5a5594b11a41cd5314b22187318c3809412), (28, 0xb7acea9e899c25391e1d845ea759af68d785b14e4e11b3d4d5348ab278781484307019), (28, 0xb8abba929b9ee5d8ce2483df1751b1689895c94a4cd0c3ccd5340a926c711704e09005)],
  #[(28, 0xb6ac4aae87a025a91a187fdfa769b469977585514d10f3e4d52f8a72407b16c4d0b817), (28, 0xb7ec5a76999be618fa29805e8729b76497d5c5494e91d3f8d534cb023c841584607814), (28, 0xbb58f6398d6318b62989621876198561183609816017f5f97d5f17b5e9795e1775d975), (28, 0xba6cca76929c2658d61f821f4751bd65d755a9564f50f3e0d9314b726070174450c402), (28, 0xb8ac6a7a979ea598e21b851ec77db4655755c54f4c911404dd334ab2386d1a44b0b001), (28, 0xbb2cda8e8a9d24f8ce29845f2775b66717559d594a51e3d8ee310a72706c17c3b0a813), (28, 0xb6ac5ab2889fa5891e19801fb761b569d75589524d50d3e8d62fca5244791644e0bc15), (27, 0x2e7af6a8a467397a2d841e975dc2649755954e4f90b410df2f8b2248831543909018), (28, 0xb7ec8a86939fe528d22082df7759be6a1755d14c4b1143cce3338a32406b1983d0c00b), (28, 0xb86baad298a02558de28819e5771bb645755b5544c50c3f8e9308aa2747815c3c0b40c), (28, 0xb5ad0ace869ca6490a18811ee73dbf681755794a4e910408d7304a22787f184440940f), (28, 0xbaabea9a969f65492e1d815ef765ad6a575599574d1173c4d8340ae23c7c1504a08011), (27, 0x2e8b1eb6a2e6796e488adff7a1de6bd995d56b5153748cfd380cf290801704808c0d), (28, 0xb82c9aae859e6638ea1e825e3739ae695755cd4d4e1163fced2eca9224841804c09806), (28, 0xb92cbaca8f9ba519022a7f5eb74dbc6a975581514c11f3d0de348a126c7514c460d007), (28, 0xb62d1a8a949ae4e8fe2381df9769c064d755a5474b521400eb34cb122071144430ac0a), (28, 0xb76bba9e8d9a66291225805f671dc46917558d5049d1c3e4dc31cb9228811783e0cc10), (28, 0xb66b9a82879de568f62e855f376dc568d7557d464cd153f0e530cad2688218c3707808), (28, 0xb52cfad69b9e25f9162c849f8731b26617556d414a10e3d4e4328b02347416c420a00e), (28, 0xb7abcac2909da508fa1a839fa745ac679755c94b4ed243c8db32cb425c731604008816), (28, 0xbaec0ac6899c65c90e1c859e2729b167d755a1584b922418e12f0b322c77194470b803), (28, 0xb8eceaa6959a26190621809e6749b3689755c1424bd18420e8324a62187b19c3f07c1a), (28, 0xb5eb8a92849f26092627829ea755b866d75585444e51d424ec330b8254761683808404), (28, 0xb72caa96839ee5a8da31831e7735c3685755b9494a9203ece22f4b624c721a04107012), (27, 0x2d3b0eaaa3a6f95e3b89a0d7c5c96c1945d55c5012b448ea344b52587e1884d0d419)],
  #[(27, 0x2dbb06ada6a6a94e46889fe7d5e07059d5d55d5213c464f739cc6280941f4560a405), (28, 0xb96bfabe999b25d8f23080df0721b9669755b1554991340cda350ac21c7a1903a09c17), (28, 0xb56c4a7e8c9b64d92a2f83ded741ba659755bd434d91a414e6320a82306f1484f0c814), (27, 0x2ed4250841d064150440d02405003fcfe3f4fc3ecfa3e4f83dcf63d4f43ccf23c4f0), (28, 0xba2beaa295a02508ea2684de2731b968d8e5754a4d5203c0dd31cb12706f168460c002), (27, 0x2e3af2b4a2e73952438b20c78dc97119b60d605493a46cf0364d42a0901c4630a801), (28, 0xb86cca829a9a6648ee1c82dec721c26858b56d534d1183c0de330a5230841704308813), (28, 0xb9aceaae8e9e24d8d627851e875dbe6a98157d474b91e3c0d7340aa228731a03a0a415), (27, 0x2dbae6b0a2672906257fdf8735bc6518859d544d9133c0eb2fca923c6b1a44508418), (28, 0xb9ec6a928f9b2589161e845f471dbb69986571494ed233c0e730ca22207719c4f0800b), (28, 0xb92b8a9a859fa5a92230809f172dc1661805d14e4b51c3c0e6304b325c6c1744b0780c), (27, 0x2dcb1eb1a6e6f93a388ba08799dc6d99d6356150d38450f0358cb2c8871f03e0d00f), (28, 0xb5ec5a9e949b6558ce2b859e477db3695825a9554a9193c0db2f8a1258821984209411), (28, 0xb6ac1a7e839d65f8f229811f6759c5679795c1574c1113c0e9344b822470144470900d), (28, 0xb76c0aa6869f6608da1a849ed781bd6497f5a5404dd153c0e3348a72647a15c4e0b006), (27, 0x2ebb469da366a94a478920e7c9db6fd9a6156d51132448f03b4bd2b88316c3f0c807), (28, 0xb8acfa86879a26290228829f5765b765d7e5b1584a51a3c0e02ecb62447f160390d40a), (28, 0xbaabda96989f25392a1f81dee761ac6a1775a1594cd163c0da33cb02387e14c4907c10), (28, 0xb56caad6979c25c8fa1880de5779c068984599484ad0d3c0ec338b9248751803b07408), (28, 0xb7ebfaca8a9e65b8de237f9fa741b169d785b94f4f9173c0ea314a62546e184370cc0e), (28, 0xb52cdace969fe659262a841f3729b064d7c589454990c3c0e2320ab2507b1784009809), (27, 0x2d9b42afa326b97a348860979dd46bd9f63d715411f3c0d8308a02347617c4d0bc16), (28, 0xb96c9ada889da568e61d835f974db4645895bd414bd1d3c0ee318a324c81154440c403), (28, 0xb5acba8a829ee5791220801f0775b86a57d5ad4b4f10f3c0df328ad22c6d1484c0b41a), (28, 0xb62c2aaa929ea6392e19805e9749ba6658a5c9514a1103c0e5310ac2747d1943d07004)],
  #[(28, 0xb4ec8ab2909d2598f622819ea739b26597a5794249d0b3c0ef34cb726c801904a0b812), (27, 0x2ecaeeada4e719862f7f5ef769ae6817b591564c5243c0e4334a4268721643809c19), (28, 0xb82c4a7a999ba4f90a31815f7755b56918c595464f50e3c0e1300b421878188480ac05), (28, 0xb7abaaba919de518fe1b83dfb73dad671765cd4c4e5223c0dc324b5260741584108c17), (28, 0xba6c3a8e8499e5d91a2d855eb745c36558758d4d4b1213c0e82f0af278791503c0a014), (27, 0x2ed9966498e629866097e5e9765c96e5a9665895e569565494e529465093e4e9364c), (28, 0xb6ec4a82979be4c90e28811fb71dbe6697b5c94e4a9213f4ee328a62647614c4a09802), (27, 0x2e4b46a4a4a789323a8b6007b9c86d9a45e1665511a420e3344a424c82158400b801), (28, 0xb56c3a868b9b24c92631839ef73dbc661775c5424e119410e531caa22c6e1444e0c413), (27, 0x2ddb2a9da62729323c885fe7cdd56c999625605612c490ff398be2d49c1b44308015), (28, 0xb8abead6849da4c9222982ded739bf6758f591524990f400ea30ca1228781944107c18), (28, 0xb62cfa8e959a64c8f624815fa761c1651765a9454b91f3f8ec350b222472148440b00b), (28, 0xba6bcaaa879f64c90620845f9729b56a9825b94a49d11414e4330a021c831804908c0c), (28, 0xb96c2a7a919fa4c9122b7f5ea76db06897f5754d4a517418eb308b0240701a04f0880f), (28, 0xb4ebba7e8699e4c8d21e809e9771c069d885b1534f522424e2318ad2387316c460a811), (28, 0xb82cca9a899d24c92a1b841f0781b76458557d514ad203e8e832ca223471198380cc0d), (28, 0xb5ac7aa28c9aa4c8e62a851f8725ad65d875d1554cd183e4e934cb4254771643b07006), (28, 0xba2c0aae9a9f24c90a1d83de6745c564d7d5714f4c51c41cd9310b62486b190420bc07), (28, 0xb86b8ab28a9d64c91a2f849e3751b368d7c5ad4c4ed10404e12f4b923c7e1543a0d00a), (27, 0x2dcb22b2a66709322c825e4775b46798e589444d9153c4d7324b32207d1703c0d410), (27, 0x2dfaeaafa426d9324b89e137adda711a1635685012f438f639cbf2ac7f1744c09008), (28, 0xb5ec1aba8e9c64c8e230805f4735c26a1845bd4b4d50c3d0d82eca72788018c3f0ac0e), (28, 0xbaac5ada839ce4c8ee18855f7749ae67d865b5434f11e3d4dc314b126c7a1604b08409), (27, 0x2d4afea2a226893233871ff795d76e9a06016352532458fc3bcd22e0981f0620c016), (28, 0xb6acead2949ba4c8da22821f1731ac6557e59d504e52340cdf320ae268841843d07403)],
  #[(28, 0xbaec6ac2859fe4c8fe1f819f674dc36498c585484a11b408e0340a52586f17c3709c1a), (28, 0xbb2bda9e969ae4c8fa2e831f5741b9699815cd414dd123ccde304b7218791a4470b404), (27, 0x2deb42a9a0a80932458660a7c9de6c5a562d6551d30450da334a8250811504507812), (28, 0xb66cba969b9e64c8d62580dec72dbb6718a5a5574e90b3dcdb2f0a32447b168480c819), (28, 0xb8ec9ac68f9de4c91e1a81de8765b86597956d564f9133ecdd338af2746c1784d09405), (28, 0xb9acdab68d9ea4c8de26859e7759bd6a583579464b51d3c8d633ca92307519c390a017), (28, 0xb9eb9ace939ee4c90223835e277daf66d7a5c1594d10d3e0ed300ac25c7415c3e0a414), (27, 0x2ed1a46819c661946418c621846017c5e1745c16c5a1645815c561545414c5214450), (28, 0xb76d1aae889fe5d8e22f831e9775b76518b5a1424e5173d4e930ca025c751404809402), (27, 0x2e5b12b1a1a7498a3588e13795d670d986197351533490df330a123c7d1403f0bc01), (28, 0xba2cfa9e929da618d21b811f372db56a584585404f91640ceb2f4a826c771403c0a413), (28, 0xb5ecdad6919a65990a2e809e3769af645875c9494c1133dce3314ae22c6f140490d415), (27, 0x2d6b26a3a0e7c95645886017c5db6e5aa5ed695313d434f1380cb2ac8c1b8500b818), (28, 0xb8ec3abe979f65b8ce1f801ea735bf6798a57d414c5223e4e6300b125084140390d00b), (28, 0xb6ac0a86829de5e8ee2b80df8755c4675785bd594c9103c8e8340b722072140460980c), (28, 0xb66c8aaa989b26591e277fde2741b36497e599534f11c3d0ee334b422471140410a00f), (28, 0xb86bfac28f9ce5391229821e7779b464d7a5d14a4b90e420e52ecb526479140380c811), (28, 0xbaac6aba849e6509061c835f5771b26697d595564b51f3d8d7320b9240821404e0700d), (27, 0x2d3b3ab2a5a7a97e438c6157e5d46e19c6016452135468fe368be2886b1403e08806), (28, 0xb9abaa8a9b9ca5691a19815f4739ac66d8e5c54e4a518414e2338a42587a140470cc07), (28, 0xbaeb9aa6999b6638de2a82def761b669989575504ad0b3ecd9328b8278731404b08c0a), (27, 0x2ecb06b3a26689623689a0f7ddd3701996355b5350f404db350aa254831404a07810), (28, 0xb6ebea76949d65a9262d825e6725b16818c5b14b49d1e3e8de33ca3274741404f0b008), (28, 0xb8acaaa28b9be4f92a1d7f5f6721c167d82579474ed15424ed2fcaf2607b1403d0b40e), (28, 0xb62d0a92939aa4d8fa25819fb765c2655775ad464bd203fcea348b321c70140420a809)],
  #[(28, 0xb9ebba9a9aa02518f220851e4749bd6597c59d524e1123f4ec2f0b024c7f140370ac16), (28, 0xb52c7ab6909c2578ea24829ed77dc56a1885b9514e921410dc308a52186c1403a08003), (28, 0xb7acca96879c6549221e849eb75db0691795b54f4d9193ccd634cac27076140440741a), (27, 0x2e4af29ea327b8f628859e8731ae69d8558d5749914408e7324a72487e140430c404), (28, 0xb56c5a828a9ba4e92e30841ee745bb65d765c1444dd1b418e4318a92286d1404d0c012), (28, 0xba6c2ad2959e2528fe1a7f9f071dbc6958f589434d11d3f0e1304b6238801403b09019), (28, 0xb72bda7e8e9fa6090218839ec729ad68d835a9544b123400ef310a6234811404c09c05), (28, 0xb7ecbab28599e648e62c81df2781ba68981571584a9113e0d831cb2268781404008417), (27, 0x2e0ae2b6a366b97222845fa73dbe6857f581554a10c41cdd344ad2447c1404507c14), (28, 0xbb6d1b42cfb3acdb32cbb2ac9b22c7b1ac5b12c3b0ac1b02bfafabdaf2bbaeab9ae2b7), (28, 0xb72b7ac28b9ae628f61e851f2755b36a58056d514c50d418ea320a32787a1584909002), (28, 0xb9ab7a9a959b65d9261c821f776daf67988571484f9103fce434ca72448114c410b401), (28, 0xb82b7ad68f9aa5b8e22184df9745bd6817e589544a90b424dc340ac2407e1484707813), (28, 0xbb2b7aa69b9da649121f7fdeb77dad659865b1444b5203f8e1344a02486e18c3d09815), (28, 0xb96b7ab68a99e6092a19819f3725be699795994a4c91f3d4db324b622c841743e0ac18), (27, 0x2ebadeaaa6a6e986358ae0c7b5d96d1a761d5e5390c3f0da32cb9270741444c0840b), (27, 0x2ddadeb2a4e6895a3f862107a9cc6d9a15f5725493d464d833caf224771a43a0c80c), (28, 0xb7eb7ada8e9f6588f21b809f5751ac64d8b58d464d91b410ed328a1274721683b0b80f), (28, 0xba6b7ab2989fe518ea25839e8769b1675845c1414a51541cdf350a2230761884b07011), (27, 0x2d3ade9ea0a6c9521a805e5761bf68d8d5d1584e521414de314a924c7b17c420a40d), (28, 0xb66b7a86889d6578fa2c859f4771c369176575474d1133f4e6310ab26c831843807c06), (28, 0xbaab7aa2999c65a8ce2e7f9fb759b86517a5a5534a123404e8308a82287f180400c407), (27, 0x2daadea7a166f972458b60f79dd26f1a86395f5592645cf73bccc2d06d15c440a80a), (28, 0xb56b7a92909ea4f91a20835f872db96498f5b5454c1223e8d92eca62687c1a04309410), (28, 0xb8eb7a8a929fa558da2a829fa71dc267d85591594e1113ccd7318b523c6f190480a008)],
  #[(27, 0x2e4adea5a1280966478be047c1ca701975fd735412f478f2394c02c8961ac5c0800e), (28, 0xb86b7aae8c9de4e92231845e274db26897b5a94b4e91240ce32fcb82387d150390cc09), (28, 0xb8ab7ace919d25390e30815e6741ae6a98a5ad404b11d3ece931ca52208216c4507416), (28, 0xb5eb7a8e869ee5f92e26825ec75db766977581434ed1c420eb338b7250781643708c03), (28, 0xb52b7a76839a6508de1d80de973db566d8159d4d4cd1a400e7334b3264801984d0d01a), (28, 0xba2b7a7e979ca5e8e622855ef721bb6958c5b94c4b90f3d8d6348b025c711783f0d404), (28, 0xb9eb7ac6949f24d9062482de3781b0665785c5574d50e3e4ee304ad260751603c09c12), (28, 0xb6eb7aba879ce6590a23801f6739ba655895a1554dd143c4ec2f4aa2346c19c4608819), (27, 0x2deadeb4a36798d2277f5ee775c56617c5bd494ad183e0e02f8b121c791944a0b005), (27, 0x2d8adea0a5a7094a408a6127c5cd71191609655093c45902374bc290951cc4f0bc17), (28, 0xb5ab7abe899e2638ee2881de4779c1671835854f49d243d0e230cae218701544e0c014), (28, 0xbb48420c82204801fc7e1f47c1ec7a1e4781dc761d4741cc721c4701bc6e1b46c1ac6a), (27, 0x2e1b2eaaa266d97e3e88e027cdcf6b9a863d655112948cf9358d02bc931a8640b002), (28, 0xb9ec1ad6859ae5792e2f7fdea761b1671825b5464b11840cd732cb62646a178460c401), (28, 0xb5ed0ab2979ce5d8d61d7f9f8729ac6918d591514b5123ece0324ad2246a15c4f0c013), (27, 0x2ebb12b4a0e7d94626829f4745c1689785ad53499163d8e534ca32346a1a43e09415), (28, 0xb56bba968f9a2658e62b825fa759b266d8b57d404d521408e1310ae21c6a1584b0b418), (28, 0xb66c5ace92a02628e21a7f5f1739ad669815b9484d90e41ce833cb822c6a154430a80b), (28, 0xb62bfaba9a99e598da21859ef775b068d86585414e91a3e8ed338b42286a14c450900c), (28, 0xb82d1aa2829da538de2c855ec765bc6657b5c14949d223ccec320a72586a1743a0bc0f), (28, 0xb9abdada849c2618f62083de371db66618c5a5584c9203d0e92fcac2506a1844d08811), (27, 0x2e4ae6a7a1a7f962468c6037c9c9709965f97253d2e474f1390c22c4981a84c07c0d), (28, 0xba2c2ab6999ee4e9061f839e5741c46557c56d4e4c11e424d830cb52446a198440b806), (27, 0x2e2b0ea6a52698ea18845e7771ba649795894c4bd24418da328b72546a18c480a407), (27, 0x2dfb1ea0a567e9523388a0d7d9d56f5aa5dd7352d133d4e2334a22486a1943c0c80a)],
  #[(28, 0xb6abca768a9e25690a1e84df577db867d8a5d1424ad0c3f4eb348b22306a1504109c10), (28, 0xb4ecdac6989e65e91630851fb74db76797f58d4a4d119400d92f4a42186a1483d08408), (28, 0xb7ac0a8a969ba638f22d819e872dbf685885a9434cd0d404ee31ca02406a19c380d40e), (28, 0xb96cca868e9f24f8fe2e801ed779b36818e581504f9113f8e72f0a925c6a16c4a07009), (28, 0xb72baaa6879ea5b9262981de2721be651855bd4d4f51b3dcdf304b926c6a1644208016), (28, 0xb8ecaaca8d9d64d9221b815e9769b965d7a571544f1143f0db330b02786a17c4e09803), (28, 0xb6eb8abe889d26490224805f7731bb64d87599564e1153c8ea2f8a82386a1a04708c1a), (27, 0x2d4b22aba46719563b896087b9e070da96256c5493b47d05374c02986a1443b07804), (28, 0xb76c6a8e9b9de5292a27811f9749af69d83575554c50f410de2ecb323c6a1884007412), (28, 0xbaac9a7e909aa5c91228841e6735b5699805c5474e5103e0e3350a12706a170370a019), (28, 0xba6cfac28c9b25a90e1982de475dc06457d579594dd173fcdc344ab2686a1683f0d005), (28, 0xb5abea7a939be6091e1c831eb751c56958459d454a10b420e6318aa2206a160490cc17), (27, 0x2ecb3aa4a2e72942348aa127c1db6d19d5d96855d2a470ef314a52746a180390ac14), (28, 0xbb5fb7e9f97e1f77d9f57d1f37c9f17c1ef7b9ed7b1eb7a9e97a1e7799e5791e3789e1), (28, 0xb8ebaad68c9d2529122d835e1729c566581585534ed193c4da348a9244721844b0ac02), (28, 0xba2bdaaa949fe4f8f228849e1739b86898d57d494d11f3c8dc318b32786e164450c801), (28, 0xb9eb8aca959f64e90a25831e1779ae669795bd584cd0f3e8ef308ab258731583d0a013), (27, 0x2dcaf2a8a26799764b8ae06785c76f593611715313c468de300b82686c16c4407c15), (28, 0xb92c4abe969de538da20839e177db768189571474a118418d6314b9224801683c0a818), (28, 0xb86b9ab68b9da4d91e3084de1749b16917d5a54d4e511408e22f8b72347c14c3b0d40b), (28, 0xb6ed1a9e909f2518e629815e1751c369d7f56d434ad233fcd7334ac22c7b18c390c00c), (28, 0xb9abead2859c6628fa21841e1721b46598a5a9594c1213d4e72f4ad2546b1884e08c0f), (27, 0x2d9b1ea9a5e6e91a26805e173db2645805a1524f91e3cced330b6220701484009c11), (28, 0xb5acda8299a025c8fe1e821e1765ba66d78591414b11c410db2fca026c7e1a03f0b00d), (28, 0xb96c6a9a829e2658d22283de1769c26518258d444e90d3ece533ca627078160470d006)],
  #[(27, 0x2e0b2aaca1a7a9863b87e0a785cc6bda65d97452d3645d003b8bc2a8872085e09007), (27, 0x2e9b26a5a6a7297e27801e1771ad67d7a5c9454c91b40cea31ca7218751984f0780a), (28, 0xb7ac5a7a9b99e5e9262382de1735c16a57e581564bd123f0e9310a22646f1803a0b810), (27, 0x2d8b0eaba2a7b9924386a02785d66d59d6396d5550b3d0e0320b0260811a43808008), (28, 0xbb2cba7e919b25692224859e1755be6558b5894849d16420d932cb123c7f15c4d0700e), (28, 0xb4ebfa8e879ae508d6197f5e1781c46a18c5c1544e11d404e6328ae248771704109409), (28, 0xb5eceada929aa5a9022c80de1761b0649885cd4a4c5143d8e130caf2306d1444a0cc16), (28, 0xb76ccac2839be598ce2a81de1741bb6618f5b1464d51041cec324a4240831504c0a403), (27, 0x2dab22a4a367398e4a87214785d1701a35ed6e5012944cfe360c1284941d0480c41a), (28, 0xb56cfac6939d6588ea1d7fde1775bf6a983595504a90c3dce834cb52387a1743708804), (28, 0xb52bba86849b6548e2187f9e174db9671855ad4e4b9153e0eb344b42748419c490bc12), (28, 0xb7ec1a8a989a66090631825e176db665d8657951499223f4dd340a825c791544207419), (28, 0xbaec2ace889c25b9161b855e1725b36857759d574b524414e32ecb222876190460b405), (28, 0xbaad0a768e9a2558f62f845e172dbc679875754f4dd0e424df338a524c711943e09817), (27, 0x2e2b02aea3e7e95e378ba04785d76b1a55f1665093d480f9390d428c7d17c4308414), (28, 0xbb6b6ad6b4aceb2ac6b0abeaeab6acaaeaaaa6a8a9ea6a96a4a8ea2a86a0a7e9ea769c), (27, 0x2e2b1e9ca627896a1c855ea781b564d765bd504c112408db338ac23c6e19c4c0a802), (27, 0x2e9b3a9ca466f8de1e829f374dbf659775a5554f10e3e8d8310b925c72170470c001), (28, 0xb7ec4a729b9c6638f62b801e7725b96457c5c1484e51c400d7348af238831604508013), (28, 0xb5abfa72949c25e9221a835ec749c3699855a1464a50c424e431ca82246b1584a0d015), (28, 0xb86c2a72909f65d8d218859f6761b865d815814f4e1203dcee320a4220741883f07818), (28, 0xbb2d1a728e9e65c92621811e4731c46497a5ad514cd13414d6318b6260781504b0880b), (28, 0xb9ecaa72969da628ce19825f073dc56558d575564b91b3d0e334ca62307e16c480840c), (28, 0xb6abba728c9ea559061d849f4779b76858c5cd444b10b3f0ea350b122c6c14c400a40f), (28, 0xb7ac3a72999a25f92a24831e2739c26a97f585544b5103f4e7314a32686d1783b0bc11)],
  #[(27, 0x2e3b229ca1e6a9923a8c20f7bdd56b1a763d6a52528478eb2f0ab264751543e0b40d), (28, 0xbaed0a728f9a65491a23841f1775be665845b1434c5113c8ef2fcb021882168410c406), (28, 0xb6ebda72939de5992e2c821e572db367d8b5b94d4991d3e4e0344a2270731484e0ac07), (28, 0xb56c6a72899ee608d62e815f2721b06797b5d1524bd1641cdc2f8a027480184460a00a), (28, 0xb96c0a72929fe4d916297f9eb771ae68d805794b4a918410ec300ae244711a44d08c10), (27, 0x2d7af29ca22809864488a0b7b9d06f19c5e55c5153d485013b4d02cc8d1e83907008), (28, 0xb4eb8a72839b6528e61b7fde6765bd6918e5c9594e91f418df30caa250791804309c0e), (28, 0xb72c1a72959ca5191e2880df977dba66187595404ed173ccd933cad2288417c380b809), (28, 0xbaacfa728d99e578fe3184de3729bb6758957d4e4d90d420de334a7254701903d09416), (27, 0x2e0b169ca6a6c942408be067e1d66d9a26296351d3e43cf1388c12d47618c490b003), (28, 0xba2cda72849ba5890e2581dfa76dad681825c5534ad143d4e62ecb724c7d15c3a0901a), (28, 0xb66bea72869ce5b8f22a845fb769c16a17d56d424c91a3e0e132ca9258811a03c07404), (28, 0xb9acba728b9fa5390a2d805ed751c06517e5b5414d1243d8dd324b821c771983709812), (28, 0xb52b9a72829ae4f8da1f809e8745b4669835994c4d5193fce9330b226c7f1944f0cc19), (28, 0xb92baa728a9f2658fa26851e9735af695865915849d1540ce8328a52407c144440c805), (27, 0x2ddb269ca5e7493a3b881fd7d5d76c59b6216255d233f8e52f4b42786f1744207c17), (27, 0x2d8b329ca167595a3889e0e7ddc76c9a95e16752937488fb368c2284921ec590d414), (27, 0x2ed2789d2709b26899260972589525093248912408f2388d2308b228892208721885), (28, 0xb7abdac68a9f6578e62180df7769bc65585579524a11c3f8e22ecb8214821704f0a402), (28, 0xbaabaaae939da5f8da2b805f2741c165d8c5894a4ad13410ef2f0ad2147619c430d001), (28, 0xb5ab9aba889ea628ea27819e6781c0679825814e499233cce1314b0214721504d0c813), (28, 0xb56c0aaa85a02548d224855f5735b66817a56d554ed1d400df324ab2147014c480cc15), (28, 0xb9ad1a7e879ee588ee2a7f9ea745b3645845cd564e90e3f4da31cb32147c17c3d0b018), (28, 0xb6ab8a96869c25d90e2e841e874dba6a58f5755449d183d8ed334b52146e160420ac0b), (28, 0xb72c4a8a849d664916227f5f3765af6498a5a14f4d512420dc350a9214731983b0c40c)],
  #[(28, 0xb62c9ad6899ce508ce31829eb72dbe69d7c571504d115414e933cb72146d1583f09c0f), (28, 0xb6ecaa8e829fa5b8fe1c849ee759ae659815c5514bd0c40cd930cb4214831683e0d411), (28, 0xb66ceab68f9f25292e18831e4721b56618958d4b4a522404ea34cb22146f15c450980d), (28, 0xb4eccace979e2609122f859fa749b96757e595494cd1b3fcd82fca32146c1443c08c07), (27, 0x2ddafab6a426c90a1f851f1729c2671785c14d4a91f3f0d6338a82147d16c380b40a), (28, 0xb9ed0a828b9c6658de1a815f9731b7689885854c4c91e3dce6344a1214791904c07010), (28, 0xbaecfa7a8e9ae539222583df0771bd66d865b9424c1103c4ee2f8af21484164400c008), (28, 0xba2c8ad28c9a25c91a29801e977db0669765a5464e1243ecde340a221481174490840e), (28, 0xba6cba9e999d25e8e2267fde376dac685795d1474c51a408ec318a6214741944e08009), (28, 0xb92c2a86839ca6192a1e835fb775b164d8d5a9484dd0b3e4dd330ae2147818c3a0a016), (28, 0xbb2bfa9a989aa4e8f62d82df473db8695835c9404d9113d4e0300b92147b1a0460bc03), (28, 0xb5ec7aca9a9de4f8fa1984de771dbf6517f5b1574b1163e0e4320aa214711544b0b81a), (28, 0xb82c3a769b9b6519063081df675db468d8b591454f10d3c8e3308b6214771844a0a804), (28, 0xb8ac1abe8d9fe558d62c809e2755ad6997d59d434f9213e8e5348a42147e1804408812), (28, 0xb8ecdaa29499e6390220811e5751b2691775bd444b91741ce732ca52147a1a44107819), (28, 0xb52c6ab2929be568f223825ef779c46a9875b5534e520418db304a72146b1483907c05), (27, 0x2e1b16a4a56799661d839ed725c36658057d594f5143d0eb328a02147f1784707417), (27, 0x2e5af2a9a5a6996a4786e087e1ce6eda85ed6b56119424d7310b1214751883709014), (28, 0xbb6809fe7e9f67c9ee7a9e6789de769d6749ce729c6709be6e9b66c9ae6a9a66899e66), (27, 0x2e0b06a4a5a668fe2b82de5749ac6a97a5b14f4e9153d8e62f4b222c811644d0a002), (28, 0xbaecba829099a5a92a21845e9779ad6757c58d564d51d3cceb300aa2247a184420d401), (27, 0x2e9b16a2a1a66972488b2147a9d07159462565531203c8e72ecae2747b14c3e09c13), (28, 0xbaad1a7a8f99a568fa30849e2725ba67188579504e10f41ce0330a6250721983c09015), (27, 0x2e3b32aaa4e6698a4288a03791d36c5a35d97150d2d459093a4ca29c791a04008018), (28, 0xb8ad0a7e8899a6390626821f3769b86617f5b5594a91b3c4de2f0b4248801583a0cc0b)],
  #[(27, 0x2e8b1ab5a2a66976478aa0179de06b99b5dd6a51d36488fc37cd128c861fc4a0880c), (28, 0xb7ac4a769a99a6092e25835e3731c06a180589554b9113ece830ca426c6e17c390b40f), (28, 0xbb2c2ac68799a598de27841f8751c16698e5714b4b10d408dc348a824c841444807c11), (28, 0xb76b8ace9499a578f619839eb735b467d7b5cd534f91a3dcd9340b021c7819c3b0c00d), (28, 0xb72cdad29299a538ee247fdf673db969d7d57d584bd0b404e4338a125c761504f0ac06), (28, 0xb6acfabe9899a508e623831ec71db0659825ad484f51e410e3324a92787c1943807807), (27, 0x2e4afeada6e669564386e097ddd16fd926056f5093448cec2fcad27070178490700a), (28, 0xb4ebaa868599a4e8ce1d811e876dc2699875b9524f124420e1320ac23475168450b010), (28, 0xb9eceaba8399a5b91a287f5ed729b66a58b5d1444a1133fcdb31cb723871188440bc08), (28, 0xb62beac29999a588d620855ee771af68985581404e5193e4ef334b62306c154470980e), (28, 0xb5ec9aa68b99a528f21c83dfa775c365d8a5994e49d0e400d6308a22687e1a4460a409), (27, 0x2dfb2aaba12669962e819f177dbc6918356d574a5103e8da318b1264771483f08c16), (28, 0xb9ac8aa29799a5191631809f0761c4681795854d4dd0c3e0ea310a023c82160430c803), (28, 0xb96b9ab28c99a5f92618815f572dbd695785a1494c5213d0dd32cb5228831703d0a81a), (28, 0xb86c7a968299a619022d7f9f9739be6798659d464ad1c418d8350ab2606f16c4e09404), (27, 0x2d9b02b6a566693e4487a077bdd66dd9561172551264490535cbe294951d05d0d012), (28, 0xb56bca9a8d99a648e229829fb75db36658c575414cd1f40ce2314af2206b15c4c0b819), (28, 0xb5ac3a9e9199a548da2f84df4721b264d8f5c1514c9143f8ee33cb3244731803708405), (28, 0xb52bda8e8999a4d8d21a801e6755bb6857e5914a4c1173f4ed34cb92587d18c4b0c417), (28, 0xb6ebbaca8e99a5e8ea1f859f2765b56458d5a5454ed183d4e5304b82406d1904107414), (28, 0xbb6318c22f8ba2d8b22b8aa298a22789a258922388a218821f87a1d8721b86a1986217), (28, 0xb7ecea9a879da4f91617859ee735c066d875ad434c90b41cde308b52247d1784e09c02), (28, 0xbb2c7ac2849f6528ee17825fb72dba68d7e5c1474f50c3ece72f8b022c75190440cc01), (28, 0xb7ad1aaa839fa4d90e17821f077db26998c58d454c5153dcd8338a92547f1544607c13), (28, 0xb6ec6ada8c9ba628de17839ea775b96a179591404d110420e22f0b2260711804207815)],
  #[(28, 0xb5ec8ace9b9d6508fe17845e8721bd655805b5584ad173e4e5318a82187214c4c0bc18), (27, 0x2eab12b5a0a7293a3a85e147d9d46c1a16156c5093e474f436cc42cc9a1e45708c0b), (27, 0x2d9b36aca3a7b9524a85e0b799c76d1976216553528491033b0d22c46e158470940c), (27, 0x2e4b32a9a526a97617815f3759c46717d5b9414ed0d3f4ef2ecaa2386f1944d0840f), (28, 0xb5acfaca859d2659061780ded745be67d77575494e512404d6300a42748118c4309011), (28, 0xb9ecba76979de638d217829f1741c364d8e579544bd193d4e1350a72287c164490880d), (28, 0xb8ac5a96939ae648f21784de976dbc645785854b4b923414d9324b92506c1884a0a006), (28, 0xb56c9ad2969be5b8f617809e4781c2691865a14a4b10f3c8eb334b82447417c3a07007), (28, 0xb4ebda92889a6518da177f9e2779c56a58a5c5554d91e408e432caf240781743f0980a), (28, 0xb8ec2a7e9a9e65a8e217849f273daf6a98959946499213f8df2fcb725877160380c010), (28, 0xb9abba8e999ce5791e17819f5731ad6658f5bd4f4a916418e3330a225c7b144450d008), (28, 0xb76b9ac69599e558fa1783dec739b56817c5d1514f11b3d8da344ae220761a0390c40e), (28, 0xb82bcabe919c26091a17811ef771b16518156d594d51c3f0e034ca124c6d19c3d0c809), (28, 0xb6ac3ab6899fe5992217805f9765b669576581534cd0e3e0d72f4a62487a1684f0b416), (28, 0xba6d0aba8a9b65891217831e5755c16497b57d574e118400dd33cac26c6b16c400d403), (27, 0x2e1b069ea4a7c9723385e157e1da6dd9660d625393747ced31ca321c73184410801a), (27, 0x2dcafea1a368097e4285e107adc96b1a260969559223fcee30ca523c801484b0a404), (28, 0xbaebea9e989ea5690217801fa75dae6618d5714c4e913424e8320a0264701703b0ac12), (27, 0x2e5ae2aba2e6897a4b85e077d1ca6fda75e96752130480f3370ca2d08c2083c0b019), (28, 0xb62c0aa2909e261926177fde774dbb6698b5cd524a5113c4e6314ad2787e1983e07405), (27, 0x2e8b2aa2a3e718d617835f7761b36757f5c94449d1a410e9304ab23484150370a817), (28, 0xb52baa82869b2538e6177f5e3749b8679845a9504b5143e8ea340b6270831a4480b814), (28, 0xbb41a0641805c160541404c120441003c0e0340c02c0a0240801c060140400c0200400), (28, 0xb52c4aaa8d9da5d9022181dea771c26958e5d1574dd1e404d92fca222c721583707400), (28, 0xb4ed1ad6999f66291a2b83df375dbb67d8359d4b4bd143e0dd304a52246e14c3807000)],
  #[(28, 0xb96c3ace859ce618de25849e4755c565d855c9474d5233d8de338a02387c148410b800), (27, 0x2e7b02b4a126a95a4a8c6017b1da6cd9e6056c51517408d6328b526c6c180450c000), (27, 0x2eaaf2ada567597a358aa007c5cf7019662d615252c455063b8bb2b0781a4420cc00), (27, 0x2ddb3eaca268096e30835e776db86558c599434e9183cce7310a1260731444909800), (28, 0xb7abeaca8b9ee558e222811f8761ba64d8657d534a51d3fce32f0b9218831744d09c00), (28, 0xb86c9aa2879ba608fe2480df4741af6a58d58d424a9243e8d7344b02506b1944b0a800), (28, 0xb8ebbada8a9ca539162e82de272dc366982589514e51a3c8d834caa248701884c0b000), (28, 0xb7ecca9e889de5090e18851ef739c1665885a5444c10c420df300b621c7e17c4f0a000), (28, 0xb62c7a9a8e9fe5f91e1e7f5e5745b9685895c55949d0f3dce1324a8264821843908400), (28, 0xb66baa92829be5a9062f841f777dbd69d79581414b916400e031cae2787d1903b08800), (28, 0xb72b8aba8c9a6638fa1f855f0759b16a97e571524c90e410eb318a42707b15c4a09400), (27, 0x2e2b229da5a799623986a167adde6d9945dd705393144103370cc2b48d1bc680ac00), (28, 0xb6acbac69a9ae528ce28815ee725b2649845914d4d920424e5314ab25c8119c3a08c00), (27, 0x2e0b0aa2a5e679963d8a60c799d36b5a85e16d5413b44ce42f8b32307f1684e0a400), (28, 0xb6ec5a86989c24d91226809f9721bf66d7c5cd4f4a11f3ecef32ca7268771504809000), (28, 0xba2bfaa6939fa518ee27845e3735b76918f579484cd213c4db320b22746d16c470c400), (28, 0xb56ceac29b9d25790a1c7f9e9765c46997f5a94c499113d0ed33cb124c761643c07800), (28, 0xbb2c6abe869f2548ea19821fa729bc689805bd464f10b3f4e92f4af22874198430d400), (28, 0xb5ac1aae8f9b64f8d22d839fb731b06458a5b9584b51b3f0ec334b723c7a1703e07c00), (28, 0xb92d0a8e919ea4e8f22c7fded71db568d7a5a1564ad1941ce2340a3254841603f0b400), (28, 0xbaecaa7e929a2599262084de8781ac6717b595554d11c3d4ea308a92207918c440d000), (27, 0x2d7af6a0a0e7892223819f2751b46817d575404e122414e8350b4244751783d08000), (27, 0x2e9b369ea427199236876097d5d26f9985d96b5513e434f9368c32e0961c4460c800), (28, 0xb9ab9a96949b25c92e1b829f6775ae6758756d4a4f5123f8e6348a624080154400bc00), (28, 0xb4ab7a728199a4c8ca177f1e1719ab641755693f4950a3c0d52e89f2146a1403606c00)]
]

def packedCols : Array (Array Nat) := #[
  #[0x3ffffffc000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, 0x4000002000000400000100000020000004000000800000100000020000004000000800000200000040000008000001000000000000080000010000004000000800000200000040000008000001000000200000080000010000004, 0x4000001000000200000080000010000002000000400000080000010000002000000400000100000020000004000000800000200000040000008000002000000400000100000020000004000000800000100000040000008000002, 0x4040000008000001000000400000080000010000002000000400000080000010000002000000800000100000020000004000001000000200000080000010000004000000800000100000020000004000000800000200000040000, 0x4100000020000004000001000000200000040000008000001000000200000040000008000002000000400000080000010000004000000800000200000040000008000002000000400000080000010000002000000800000100000, 0x4800000100000020000008000001000000200000040000008000001000000200000040000010000002000000400000080000020000004000000800000200000040000010000002000000400000080000010000004000000800000, 0x4000400000080000000000004000000800000100000020000004000000800000100000040000008000001000000200000040000010000002000000800000100000040000008000001000000200000040000008000002000000800, 0x4000800000100000020000008000001000000200000040000008000001000000200000080000010000002000000400000080000020000004000001000000200000080000010000002000000400000080000010000004000000000, 0x4004000000800000100000040000008000001000000200000040000008000001000000400000080000010000002000000400000100000020000008000001000000400000080000010000002000000400000080000020000004000, 0x4010000002000000400000100000020000004000000800000100000020000004000000000000200000040000008000001000000400000080000020000004000001000000200000040000008000001000000200000080000010000, 0x4001000000200000040000010000002000000400000080000010000002000000400000100000020000004000000800000100000040000008000002000000400000100000020000004000000800000100000020000008000001000, 0x4000020000004000001000000200000040000008000001000000200000040000008000002000000400000080000010000002000000800000100000040000008000002000000400000080000010000002000000800000100000040, 0x4000040000008000002000000400000080000010000002000000400000080000010000004000000800000100000020000004000001000000200000080000010000004000000800000100000020000004000001000000200000080, 0x4000200000040000010000002000000400000080000010000002000000400000080000020000004000000800000100000020000008000001000000400000080000020000004000000800000100000020000004000001000000400, 0x4008000001000000200000080000010000002000000400000080000010000002000000800000100000020000004000000800000200000040000010000002000000800000100000020000004000000800000100000040000008000, 0x4000080000010000004000000800000100000020000004000000800000100000020000008000001000000200000040000008000002000000400000100000020000008000001000000200000040000008000000000000400000100, 0x4002000000400000080000020000004000000800000100000020000004000000800000200000040000008000001000000200000080000010000004000000800000200000040000008000001000000200000040000010000002000, 0x4000100000020000008000001000000200000040000008000001000000200000040000010000002000000400000080000010000004000000800000200000040000010000002000000400000080000010000002000000800000200, 0x4200000040000008000002000000400000080000010000002000000400000080000010000004000000800000100000020000008000001000000400000080000010000004000000800000100000020000004000001000000200000, 0x4000004000000800000200000040000008000001000000200000040000008000001000000400000080000010000002000000400000100000020000008000001000000400000080000010000002000000400000100000020000008, 0x6000000400000080000020000004000000800000100000020000004000000800000100000040000008000001000000200000080000010000002000000800000100000040000008000001000000200000040000010000002000000, 0x4000008000001000000400000080000010000002000000400000080000010000002000000800000100000020000004000000800000200000040000010000002000000800000100000020000004000000800000200000040000010, 0x4020000004000000800000200000040000008000001000000200000040000008000001000000400000080000010000002000000800000100000040000008000002000000400000080000010000002000000400000100000020000, 0x5000000200000040000010000002000000400000080000010000002000000400000080000020000004000000800000100000040000008000001000000400000080000020000004000000800000100000020000008000001000000, 0x4000010000002000000800000100000020000004000000800000100000020000004000001000000200000040000008000001000000400000080000020000004000001000000200000040000008000001000000400000080000020],
  #[0x4400000080000010000004000000800000100000020000004000000800000100000020000008000001000000200000040000010000002000000000000100000020000008000001000000200000040000008000002000000400000, 0x4080000010000002000000800000100000020000004000000800000100000020000004000001000000200000040000008000002000000400000100000020000000000001000000200000040000008000001000000400000080000, 0x2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007fffffe0000000000000, 0x10000800000200000080000040000010000004000000008000002000000800040000010000008000002000000800000200000000800000200000100000000001000000800000200000080000020000008000000020000008000004, 0x8800000400000040000001000000800000080000001000000800000080000001000000000000100000002000001000000100000004000002000000400000008000008000000800000010000008000000800000020000010000002, 0x200000000008000100010000000000100002000040000000000200020000400000000010000400040000000000200004000080000000000800080001000000000000400010001000000000008000100002000000000020002000040000, 0x800000000004000020020000010000000000010000080000020020000000000020000800004000000001000000080000400002000001000000000200002000080000000000100100000040000200000000000200000020020000100000, 0x4000000080000000002000400000000040008000008000000400000400000000010000008000010002000000000800100000000004010000000000400000800000400080000000000028000000000001000200000000020004000800000, 0x2000000080100000000200000000404000000001000000001010000000020000000004008000000020000000020200000000080000000101000000004000000000802000000004000000004040000000010000000020200000000800, 0x4000000200000008008000000000200200000000040020000000004000000100000001001000000080000200000008000000001000200000000040080000800000000200000000040004000000000900000000000024000000000000, 0x20000000020004000000020000020000000100020000002000000010000000080400000000020000000100000010400000000010000010000000082000000004000000000208000000800000004000000000100000020800000004000, 0x80000000100000001080000000800000001000000010000000084000000008000000080000001010000000080000000800000008000000080800000010000000100000000420000000100000001000000002000000021000000010000, 0x8000000040020000000000000200000020000000002000100000000011000000000040000008004000000000040020000000400040000000004000000004100000000020000000400020000000002008000000000030000000001000, 0x100001000001000000010002000002000000010000000000400000400000002004000000040000040008000000040000040000000002000000010000020000040000080000080000080000080000080000000000020000020000040, 0x200000001000000800004000080000000200000800010000008000000100000100000080000000400000000008000004000002000400000001000001000001000000040000020000400001000000004000000000020000080000080, 0x1000000400000000200800000010000000008100000000200000000802000000800000000800000000400100000000080000000004000000010000000010000004010000000010000000100400000001000000000020400000000400, 0x40000100000002000000000080000800080000000200000010000000044000000000002040000000008000010000000001020000002000000008000000040000800000004000400004000000000080000001000000022000000008000, 0x401000000010000004000000000010000020000008000080000100000000200000000800000400000800008000002000000020080000000100000400000000200000800000008002000000020000040000000000020000040000100, 0x10000200000000080000001000008000000002800000000000800200000010000200000000100000000040040000000002004000000001002000000000200020000000400000000100000800000040010000000000028000000002000, 0x800400000000400000000800400000000400000000440000000040000000040000100000000201000000020000000020100000000020000000020200000000020100000000200000000020100000000100000000020100000000200, 0x1000000020000000010000040000002001000000000004000000100080000200000020000000004000010000000401000000000000800000040020000000000010000000002000040000001000800000000000400000020080000200000, 0x22000000080000002000000100000004000000100000004000000100000004080000002000020000000004000000100000800000000200000008000080008000040000002000000000400002000000080000000020000100000008, 0x10000000000010000800001000000001000400000000020080000000000020001000008000000000800200000000100000200010000000080004000000000002002000000000000000081000000000010000020000000020008002000000, 0x40002000000040000100000000020000080000001100000002000000040000000000400002000000204000000080000008000000040000000800020000200000020000000800000002000000200000800000000020000400000010, 0x100000008000200000000002000004000100000000000800040001000000000008010000000000100004001000000000008000200020000000000100008000000002000100004000000000200008000200000000000020000800020000],
  #[0x8000000010000008000000000208000000000004000400000002000001000800000000200100000000000020800000000010000040000000400040000040000000080008000000001000200000000004000400000000020010001000000, 0x80000002000004000000404000000040000400000000800000008000000400002000000200000002000000004000040000000408000000400000800000040000004000040000000010000000800000040000000020000200000020, 0x2000000004000040000000000100000080000800200000004000000000200002000000020000080000800000400000000000801000000008010000000000008400000000001000002000008000010000000004000000020040000400000, 0x400000040000000000400008020000000000040002000008000000000080004000000400020000000000080001000010000000000200100008000000000100000010001000010000000000040000400020000000000020001000080000, 0x2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001ffffffc000000, 0x9000000100000080000002000000200000100000002000000200000100000002000000400000200000004000000400000200000008000000800000800000010000002000001000000020000002000001000000040000004000004, 0x10002000000100000040000100000008000002000000020000001000000400100000008000004000008000000400000100000002000000100000080000000004000000400000100000200000010000004000000080000004000002, 0x2000008000000010020000000040000000080800000000800000000202000000000400000001002000000002000000004040000000080000000020400000000080000000200400000000400000000808000000008000000004040000, 0x20000000800000004000800000800000004000000020000002000400000002000000002080000000004000000400000002080000080000000002000000020100000001000000000040000004100000000800000080000000004100000, 0x4000200000000040000002000001000000040040000000004004000000000800001000000000400400000000040040000001000001000000040000000010000000900000000040004000000000800000000100010000000004800000, 0x200000400000000001000020001000000000020000400010000000000040004000800000000004000080002000000000040000800040000000000100020000020000000000100002000080000000001000020000800000000004000800, 0x4000000010000010000000000800200000000008001000000000400080000080000040000000002000002000000100000100020000000010002000000000100000000400100020000000008001000000000000210000000000004000000, 0x800000800000000000800008000002002000000000002000000800004004000000000020000200001000000080000000010000080000040000200000000080002000010000000000020000008008000040000002000000000004004000, 0x1000000001000004000000004000000100000400200000008000000000020010000000200004000000000800000020000080200000010000000000008008000000800004000000000400000010000200100000004000000000004010000, 0x10000000040000000002000100000000800000200080000000040010000000000004004000001000000000100400000000020000040000000040010000800000000001000800001000000000800200000000002040000000000004001000, 0x20080000400000010000000004000020000000800000000100000800000020400000010000000800000020000000800000020000001000000040000002040000002000010000000002000000080000400000000100000004000040, 0x80000008000000400001010000000800000008000000010000100000001000000040000800000040000000010000000800008020000001000000100000800000008000000800000001000002000000100000000400000004000080, 0x400000000100008000000000100080004000000000008000100001000000000010000001000100008000000000004000200002000000002000020001000000200000000004000200000800000000008000080001000000000004000400, 0x2000000000002000800008000008000000000010000100000080000800000000040010000000008000010000040000080000000000200000100001002000000000040080000000000200000100001000002000008000000000004008000, 0x40004000000400000010000000040000004000010001000020000000400000000004000000100000400200000800000010000000400000008000000200010000040000008000000020000000400000040000000200000004000100, 0x8000000000004002000001000000010001000000000000820000000000400000200000000400080040000000001000100000000002000800000000080010000000020000020002000000010000040000000000820000000000004002000, 0x100000000040001000040000000000020000800020000000000200008000200000000080002000000000020008000200000000001000100004000000000040080000000000800020008000000000040001000000400000000004000200, 0x80002000000000020000000400000400100000000200000200000000010800000200000000020000000200000200010000000100000200000000010200000400000000040000000080000080020000000200000200000000004200000, 0x100000200000200000200000400000400000400000000000080000080000080000800000000000008001000001000000008000000000400000400000004001000000010000010002000000010000010000000000800000004000008, 0x8000000400000008004000000000080040000004000040000000020000000002080000000010000001000010000000008004000000000088000000001000000008020000000004000200000004000000000400020000000006000000],
  #[0x400100000200000002000000000200000002000004000008000010000020000000010000000200000080000800001000000400008000010000000040000000100000080000100001000000400000004000000000000000004000010, 0x800000010080000000080000000010080000000080000001008000000008000020000000040000000044000000004000000004004000000004000000008004000000008040000000004000000004020000000002000000004020000, 0x200000080000000200000200020000010000000040004000002000001000000008000020000020000000000080000001000000800020000080000000400000400000400000008000100000080000200000000001000000004000020, 0x40000000001020000000400000008000000100010000100000000002000000008000100000000810000000800000002000000000000000800400000002000008000000200000000800000040800000000010000100000000004400000, 0x1000020000000080000000084000000002000000001080000000040000000100000008100000000100000000008020000000010000000200800000004000000200000001004000000040000000020080000000004000000004080000, 0x2000000000000000000000000000000000000000000000000000003ffffff8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, 0x100004000000020000020008000000040000040000000001000000008000008000080000100000100000100000100000100000000000040000040000080000800001000000008001000001000000008000000000400000400000004, 0x20100000004000020000000008000000200001000000000200000008000040020000100000008000000001000008000000200000000080000400000020400000010000000800000020000000800000020000001000000040000002, 0x10000010000000800000400000800000040000010000000100000008000002000800000080000020000040000002000000800000010000000800000400100000008000004000008000000400000100000001000000100000040000, 0x80001000000000080000000200000200080000000800000800000000008400000800000000010000000100000100040000000080000100000000008000000200000000020000000200000200010000000100000100000000010100000, 0x10000000000004001000002000000002000800000000008100000000000008002000010000000001000080000000200000080020000000020008000000000004004000002000000000100400000000020000040000000040010000800000, 0x8000040000004000004000000080000008000004000000080000008000004400000040000040000000800000080000040000001000000100000100000002000000400000200000004000000400000200000004000000800000800, 0x800000002008000000001000080000001000000000100008000000000c000000000100000004002000000000020010000001000020000000010000000002080000000010000001000010000000008004000000000088000000000000, 0x1000000002000008000000001000000040000800400000010000000000008020000000400001000000001000000040000100080000004000000000010010000000200000000000000800000020000080200000008000000000008004000, 0x200000000200000000200100020000000000004008000002000000000008000800100000000000801000000000400000008000100000000100004000400000040000000004000100000008000000040080000020000000000100010000, 0x40000020000000400000008000004000000020200000000004000000008800000000000408000000200000002000000002000004008000000001001000000800000000000800080000100000004000000000200000800400000001000, 0x100000040000020000000040000000400000010004000001000000000008000200000200000800020000000000008000040008000000080002000000000008000100100000000000020800000000100000001000080004000000000040, 0x800000200000010000000000080000020020000100000000400000000008004000000001000020010000000400000800000000000800000400002000008000000020000080040000000000400000010002000000020000200000000080, 0x200001000040000000200010000000200000000020000000800000008008000000010000000100002000008000020000000040002000000000022000000008000020000010000000000080000001000000800010000080000000400, 0x4000000000001000200040000000001000001000000000808000000000009000000004000000200000000200000010004000002000000000210000000080000020000000002000004000000100100000000400000008002000000000100, 0x1000000800000010000000800100004000000010000000010000000008100000008000000000400000021000000000800000400000200000000200800000000008080000000002000000008000200020000000000200800000002000, 0x40000008100000008000000080000004000800000000040000000008000080001000000040000800000000800000001000000400800000800000000100000004000000100000400200000800000040000000200000008000000200, 0x2000080000000000404000000010000000002000040000020000000008080000002000000008000004000080000000020200000000000804000000020000001000000001008000004000000000004000080000040000000020200000, 0x800000400000800080000000000100000100080000000008000000008040000200000020000000040000000004000004000020040000000040000000040010000000100000000040040000040000000004002000000004000000008, 0x2000000000100200000000800000400000000080000200000000400000008010000000000800400004000002000000000010000001000400000400000004000000400000008002000000001000200000000000100000100001002000000],
  #[0x4000000002400000000080000200001000000000000400200000000008001000080000080000000000800000080200000000010000002000008000000800000080000000401000000000040008000010000000800000040000000010, 0x400000080000100000400004000002000000000400040000000000008000020040000002000000008000200000000000800002000004000020000000010000010000000200000080000800001000000800004000010000000020000, 0x400000800000000001000002002000000002000000100004000000000008000400000040000002000000040020001000000010000010000000000080001000000001000200000400000000004020000001000000000000020001000000, 0x2000001000000004000000010000001040000000200002000000000000a000000000008004000000010000010000001000000008000001000200000200000000002040000000020000080000000002000010040000000002000000020, 0x10000008000000002001000001000000000400020000000100000000008000100000002010000000000408000000000400000000200040000080000040000000000800040020000002000000002000000000400002000000200400000, 0x82000000002000010000000020000008000000002000002000000008200000000004000000200400004000000000200004000000008000000100002000000040000800000010000000010000000800008010000001000000080000, 0x20000000000000000000000000000000000000000ffffffe00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, 0x400040000080000020000000000080000100000000200400000004000001000000004000002000000020040000000080000100002000000800001000000001000000020000040000080000100000200000000000100000200000004, 0x40000400001000000020000000800000010000000220000000400001000000000010000000400000040800000010000200000000008000020000004000040000000000020000000000400008000000100000000800000080000002, 0x100000010000400000000004000001000040000000000200080002000000000010020000000000200008000400000000002000080040000000000200010000000004000200008000000000080002000080000000000040001000040000, 0x10000040000010000001000000010000004000000200000400000100000008002000000000000080000000800000200000010000040000010000001000400000100000010000000100000040000002000004000002000000100000, 0x10000000080020000000010010000000004000000000200200000000080100000000000500000000010000080000004000000001000010000000100400000000001004000000200001000000000080000004000020000000010800000, 0x800200000000200000000400200000000200000000300000000100000000100000080000000100800000010000000010080000000080000000080000000000010080000000100000000010080000000080000000080400000000800, 0x8000000000008000800002000000020002000000000000208000000000800000400000000800100010000000000400200000000004001000000000020020000000008000040004000000020000010000000001040000000000008000000, 0x8000010000001000000200000020000002000000200004000000400000040100000010000002000000200000020000002000080000008000000800000000800000100000010000001000000100000010000200000040000004000, 0x100080000100000000002000008000000008000000280000000010000000200000002001000004000000000080000000800800000100000001000200000010000020000040000000000008000008000008000008000010000010000, 0x400000000800040000000400000000100100000000000200001000040004000000400000000800000400000000100001000000000800000080000800080000000080000000102000002000000000040000040008000000000020001000, 0x4000000000002000400080000000002000002000000000210000000000012000000001000000080000000080000020008000004000000000404000000100000008000000004000008000000200200000000800000002000800000000040, 0x200000008000000080000000100400001000000000000200008000800000000002008000008000000000200008000000100000000410000000000040002000004000010000000001004000000000400000002000080010000000000080, 0x80000002000004000004000002000000020000000000200002000000040000800000008002000000020001000000000004000000200020010000000000200002000000008001000000010000800000000000200000404000000000400, 0x80001000000040000800000000200000800000000202000010000000000020200000000004008000000002000002000010000000000200080000000004000020000000400000020200001000000020000000040000000800008000, 0x2000000000020000002000080000080000800000000000240000000001000200000800000000000800004000001000000800008000008000000000010000080000000400400000400000040000000002100000000010000200000000100, 0x800000020000000000410000000040000200000000000200000080008000020000000100080000000000108000000000008020000000004000040000000008000400040000000000400000100020000000020001000000000400002000, 0x8000004000000000801000020000000000080000000200010000080000800000004000004000020000000000004400000000200000000800002000000010000200002000000000200004000000001010000000000001000000000200, 0x20000200000100000000808000000000040000000200100020000000040000000020000010000200000000010000001040000004000000400000008000000100000800000020000000004000020000000800800008000000200000],
  #[0x4000000001200000000040000800004000000000000200800000000020004000040000040000000000400000200100000000040000001000004000000400000040000001000800000000020004000040000000400000020000000008, 0x1000800000002000008000000000400000400000000200000201000000002000000800020000000002000000040800000000008000000040100000000800020000000000200080000002000000004004000000100000000102000000, 0x40000000004000008040000004000000010000000000200040000200000008000000400000008001000000100001000000000020000400000000008000020000000808000000002000800000000010000200010000000002000000010, 0x10000000100000000004000000000010000000020000000204000004000000010000080000000020000040000000008000400100000000000100200000000100200000000010000000808000000000000800400000000200080000020000, 0x20000000100000000200200001000000008000000000200000108000000400000010000000200000001000004000000020001000000800002000000000040800000000080000000080000040000200008000000004000000041000000, 0x2000400000008000000000080004000001000000000201000000002000000004000040000400000000804000000040000000002000200000000402000000080000001000000000100008000400000000000402000000008000000020, 0x202000000010000000008000000040080000000000200020000020000000080000200000001000100002000000080000000400000002001000000000002000002000002000000040000800000800001000020000000100000400000, 0x1000001000000000020000100000100000400000000000200000800000200080000000001000040040000000020000000040000000020000000008000040000100000000000800004000400000001000000000100001000004000080000, 0x200000000000000000000ffffffc0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, 0x200000010000008000000040004000002000001000100000000400000200000200000004000004000000000010000040000000200004000010000010000000080000080000200004000000010000040000000000200000100000004, 0x1000080000000040000000042000000001000000004040000000100000000080000020080000000080000000004010000000040000000102000000002000000800000000802000000020000000010200000000002000000010040000, 0x2000000008000080000000000040000100000200400000001000000000400004000000008000100001000000800000000001000400000010004000000000010800000000000400004000002000020000000008000000040080000100000, 0x10000001000000400000040000080000020000001000002000000800000040000080000040000002000004000001000000080000200000080000008000010000000000000400000800000200000010000020000010000000800000, 0x400000000200010000000000040100001000000000010000040002000000000020000002000200002000000000008000080004000000000800040002000000400000000008000080001000000000002000100000400000000008000800, 0x8000002000000200000040000800000080000008000000800000080000008020000002000000400008000000800000080000010000001000000200000000100000020000002000040000004000000400000040000008000000000, 0x40000400000001000000000040000400040000000800000008000000102000000000001100000000004000040000000000810000001000000004000000100000400000002001000002000000000200000000800000081000000004000, 0x10001000000000400000000040040000000040000002020000008000000000400008000000800000008000000200080000000010000000050000000000020080000000100000000800200000000001000080000000100200000010000, 0x20000080000800000000040000040200000020000000800004000000000200000800000000200000200100000000010200000020000000002000001000000000400004000000100080000800000020000000004000040000001000, 0x800000100000008000000000040000010010000080000000200000000020002000000004000010040000001000000400000000000400000200001000020000000010000200020000000001000000040008000000010000100000000040, 0x10000000001000400000000000048000000080000002000000000200002000000100000000800002020000000080000000008001000008000000020000000200100000000000100010000000020040000000200000008000800000000080, 0x4000000000800100000000000040020000000002000100000000120000000800000000400000000800100000010000040000000001040000000100000000008000020000010000800000400000008000000002004000000000200000400, 0x800020000000004000000060000000020000000400000000401000000001000001000000001000001000008000100000008000000008000000008080000000001000040008000000000008400000000010000001008000000008000, 0x200000010000000020000000040800002000000000000400010000200000000004010000010000000000080002000000200000000804000000000080004000001000020000000000408000000000800000004000100004000000000100, 0x400000400000001000000040080000100000000040002000000000200400000004000040000000010000000040200000100000000040000000400000002008000008000040000000000010000020000000200080000001000002000, 0x1000000000004040000000000040200000000100000200080000000020000000800002000008000000000040200000000800040000000000400000100000400200000001000000000020000100002000004000040000000000040000200],
  #[0x8000000002000200000000000041000000000008000020000400000008000100000000040020000000800000000020002000002000000000080008000000080004000100000000000200000800000000880000000000800002000200000, 0x20000004000000080000000040000020800000004000008000000000014000000000010001000000020000020000000400000002000002000400000400000000004080000000040000100000000004000020010000000000800000008, 0x100000008020000000000040000200008000000080010000000080000040000400000000000100000800001000000002000100000020000200000800000000000800001000001000000400001000001000001000002000002000000, 0x2000200000004000000000040002000004000000000804000000001000000002000100000000000000402000000020000000008000100000000201000000040000000800000000080004001000000000001008000000004000000010, 0x80000000020002000000000040001000000010200000000100010000000080000100000000400000000020000801000000000800000001000000020100000000200010000000000040000040080000000040000020000000400020000, 0x40040000000010000000044000000000400008000000020000000040020000080000000080010000000000100004000000200080000000000040000004000040000400000020000000080000008000000102000000400001000000, 0x8002000000000200000000040008000000800100000000001000800000000010000000400000400040000000400000020020000000400000800000040000002000000000210000000000200000100100000000800000020000000020, 0x100000000100000000800000040010000400000800000000004000040001000000040000000004000000104000000008000000020002000000000010000800000008004000000100000000004000400002000000000400010000400000, 0x4000800000000100000000050000000000004010000000000080010000010000800000000008008000000400000000100000004000080000000800000040000002002000000008000010000100000000000400200000000080080000, 0x200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffe0000000000000000000000000000000000000000000000000000000000000000000000000, 0x20200000008000040000000010000000400002000000000400000010000080008000040000002000000000400002000000080000000020000100000008800000020000001000000040000001000000040000000000000080000004, 0x100010000000080000080020000000100000100000000004000000020000020000040000080000080000080000080000080000000000020000020000040000400000800000004000800000800000004000000000200000200000002, 0x8004000002000000200000008000004000000400000008000004000000400000008000008000000800000010000008000000800000020000010000002200000100000020000000400000200000020000000400000400000040000, 0x1000000080000000008000020000001004000000000002000000080040000800000010000000002000040000001000800000000000400000020080000400000008000000008000020000000800400000000001000000080040000100000, 0x8000000100000010008000000000100080000001000080000000008000000004100000000020000000400020000000002008000000000030000000002000000010008000000008000080000008000000000800040000000008800000, 0x10100000040000010000008000002000000800000001000000400000100000000001000000800000200000080000020000008000000020000008000004000200000100000040000010000004000001000000002000001000000800, 0x10000000020000000001000400000000400000800040000000100008000000000002002000004000000000081000000000010000020000000020008002000000000004000400000800000000400100000000008020000000000010000000, 0x80000000200000002020000000200000002000000020000000101000000010000000100000000420000000100000001000000002000000021000000020000000040000000840000000200000000400000004000000042000000004000, 0x2000000010000020000040000000080800000020000000040000000040400000000000900000000400000000004000100000400000000020200000000800000020000200010000000000100080000000800000000808000000010000, 0x2000000000004000100000002001000000000002004000000010002000002000000000004000040010000000008000010000000010000000020000400000000002000004000000000040000021000000000400001000000000100001000, 0x800000080000000402000000080000001000400000020000000020000000008000002000004000200000400000020000000100000000020100000000200000080010000000000208000000000200000000110000000020000000040, 0x20001000000020000000000400002000000008200000000020000000100008000004000000000208000000200000100000000000200000020040000004000000008000010000400000002000000040200000000800000008000000080, 0x80040000000400000000000000010000080000040000000200800004000000040000080000000001000800000000800000800000000020000080008000000000800002000000101000000010000080000000200000004000000400, 0x10000800000000200000000100100000000100000001010000020000000000200020000000400000004000000100200000000040000000028000000000010040000000080000000400100000000000800200000000400100000008000, 0x4000008000000000800800000020000020000000004100000000000080080000000200000010000000040004000000000900000000000020800000800000080000000004000080000000080040000000020008000000002000000100],
  #[0x400000001000080000000100000000040040000000000400002000080001000000800000000000000800000000200000400000001000000020001000100000000100000000204000004000000000010000010002000000000040002000, 0x400000002000040000000200004000008000010000008000000200000000100000800000800040000002000000000004020000000000020004000000080400000000000008000000000004000008000002000020000080000000200, 0x200000000040004000080000000000800010000000080040000000000200020000000000400100000002000000008040000010000000000020002000080000000002080000000010000000040002000040000000000100010000200000, 0x100000000008000000200010004000001000000000800000400010000000000040000020000001004000000010000000200200000000000020000800040000020000001000000000800004000020000000000200010000800000000008, 0x40000000020100000000000800040000000004080000004000000100000004000000010002000000010004000000000080002000000000020000040010000100000000040000000020000200000800010000000004000000022000000, 0x4000000400000000004000008010000000400000000010000080000000800000800200000001000000000028000000000001000200000000020020000001000004000000001002000000000010000100008000000100000200000000010, 0x40000001010000000001000400000200000000100000200000001000000010400000020000000020000002000000040001000000000024000000000020000800000020000100000000008000020000000440000001000000020000, 0x1002000000001000004000000000200000200000000800000804000000001000000400010000000008000000020400000000004000000020400000000400010000000000100200000008000000002002000000080000000401000000, 0x800000002000000800000004000800000000040000200002000000000400200000080000000000100100000000800008000000000000000022000001000000000001002000000002002000000000004000100000008010000000000020, 0x8000000000800400000000000082000000000010000008000800000010000040000000080008000001000000000040004000004000000000020010000000100001000040000000000080001000000001100000000001000000800400000, 0x200000400200000001000000000020000020008000000001000002000002000001000000200000000100040001000000040000000000020000200200000000000400000400001000020000000080000080004000004000000080000, 0x200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003ffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000, 0x80000080000000800000080800001000000080000000100000001000010000000400000040000080000000100000008000000101000010000000200000008000080000008000000002000000100001000000000800000040000004, 0x200000008000004000000100002000001000004000080000000200000800000800000002000002000000000040000020000000100010000008000008000000040000200000100002000000040000020000000000100000400000002, 0x400000020000000000200000010000000000100001000020000000000040002000000200010000000000200000800040000000000100400004000000000080000008000800040000000000020001000010000000000080000800040000, 0x40000000002040000000100000010000000040020000040000000004000000010000040000001020000001000000004000000000100001000100000004000010000000080000001000000011000000000020000200000000008100000, 0x8002000000200000020000004000000400000040000800000080000008000000004000000800000080000008000000800000100002000000200000040100000010000002000000200000020000002000040000008000000800000, 0x1000000100000000401000000020000000010040000000400000000204000000200000000000000000800200000000100000000108000000004000000020000001020000000020000000200800000000400000000040100000000800, 0x11000000400000020000000400000100000008000010000004000000200000000010000008000000400000004000001000000100000200000080000008002000001000000080000000800000200000010000020000010000000000, 0x2000000000001002000004000020000000000008000080000040000400000000100008000000004000040000020000200000000000100000400000801000000000100040000000000100000080000800008000004000000000010004000, 0x8000000100000000010000008000080000040000000100100000000000010000020000008000400000000100008000800000000000120000002000000000400000000800000000010000004000100000000004000800000000020010000, 0x100000020008000080000000000020004000000004000020008000000001000040000000000401000000010000000040000000110000000080000000200400000002000004000000000100000000800000800100000001000001000, 0x20000800000080000000000200001000000020800000000010000000080020000002000000000104000000100000080000000000100000080020000002000000020000040001000000008000000020100000000400000004000000040, 0x8000000010004000000400000000200000004400000000200002000000000200010000040000000100008000000000800000000100008000000020000100020000000000800040000000004200000000080002000000002000000080, 0x4000080000000800000000800000080002000002000001000010000000000008000000400200000008002000000000400000000180000000000010000000004000008000000000400000400000040004000000001001000000000400],
  #[0x100000200000000400002000000000100008000000020000000080002000080000004000100000000020000000080010000000000104000000000040001000200000000000200002000001000000002040000020000000000200008000, 0x2000000400000100000000402000000080000000001000000801000000004000400000004000000000020000400008000000000100800000001000000004000400100000000000801000000002000000002010000000040000000100, 0x40400000000002040000008000000020000000200000004000010000000002020000000800000002000000020000200000000100000800200000400000000010000000400000040400000010000200000000004000020000002000, 0x80000001000010000010000001000000010000000000800001000000100000400000020001000000010000800000000002000000100080008000000000800001000000004000800000040000400000000000100000210000000000200, 0x10000004000000001000800004000000000200010000000080000000020000080000001008000000001004000000001000000000100020000040000100000000000400020010000008000000008000000001000008000000100200000, 0x800000000800001000000001000200000000080000400004000000000800400000100000000000200200000001000002000000000100000040800002000000000002004000000004004000000000008000200000002004000000000008, 0x20000004000080000040000000012000000000010002000000008001000000001000000002000004000400000000004000000100200001000000040000000800000010000200000000040000001000008008000000400002000000, 0x200000040000100000000004000100000000800000008000002000040002000000000800000020000000040080000100000000000100004000400000000002800000000100000000200020000080000000000400010002000000000010, 0x1000002000000000040000200000040000800000000000400000200000400100000000002000010010000000040000000010000000140000000010000080000040000000001000008000800000000400000000200000000008000020000, 0x400008000000008000080000008000400000200000000000420000000000004000080020000000400000000200020000000000100000100002000020000000004000002000000020010000000080000100001000000800001000000, 0x10000000000040000020008000000000040000002000800008000000100000040000000100000080008000000004001000000000000102000000000100000010000080000008020000000000008004000080000000080000200000000020, 0x800010000200000000010000000400200000000002000000100800000000800080000000100040000000000010000080000000100100000000400800000000200000000100400000100000000010000800000040000000080400000, 0x4000000000200020000000002000000804000000100000000008000020000000040000000880000000800000002000400000000000100040000000008010000080000000400000000080080000000004000040000000400080000080000, 0x2000000000000000000000000000000000000000000000000000000000000000000000000000000007ffffff0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, 0x40000100002000000040000000200000020000000408000000800002000000000020000000800000011000000020000080000000010000040000001000080000002000040000000000800002000000200000001000000020000004, 0x400020000040000080000000000040000080000000800200000002000004000000002000008000000010020000000200000080001000002000000800000004000000010000020000200000080000100000000000400000100000002, 0x800000004020000000020000000020100000000100000002010000000010000008000000010000000018000000008000000008008000000008000000010001000000002010000000008000000008040000000004000000008040000, 0x8000400000040000008000100000010000001000000100000010000001000000000800000100000010000200000020000002000000400000040000008020000004000000400008000000800000080000008000001000000100000, 0x8000000008000004000000000820000000000002000200000001000004000400000000800080000000000010400000000040000020000000200020000100000000040020000000000800100000000002001000000000080008000800000, 0x100000000020000800020000000000010000400010000000000800020000800000000040001000000000010004000100000000000800400010000000000100040000000000400010004000000000020000800001000000000010000800, 0x10000400000000020000002000010000000004200000000000200400000020000400000000200000000010010000000004008000000002000800000000400008000000800000000200001000000010020000000000050000000000000, 0x10040000010000000800002000000800000040000080000020000001000000000000400000200000010000020000008000000400001000000400000040000080000040000002000004000001000000080000100000080000004000, 0x20000001000004000200000200000000010080000000010000040000200000000001000080000000012000000040000000004000040008000000000200000004000000200001001000000020000200000000040000002000010000, 0x1000002000000008000000400080002000000008000000008000000020080000020000000001000000010800000000400001000000100000000102000000000020040000000008000000004000100010000000000102000000001000, 0x4000010000000001001000000008000008000000001040000000000100100000000400000020000000010008000000001200000000000041000001000000100000000008000100000000100010000000040002000000000800000040],
  #[0x2000000200000400000000201000000040000000004000000404000000002000200000002000000000010001000004000000000002000000000800000002000200080000000000400800000008000000008040000000020000000080, 0x1000000000008080000000000080400000000040000400100000000008000000200004000010000000000010080000001000010000000000100000200000800400000000400000000040000200004000008000010000000000080000400, 0x200004000000100004000000000401000000100000000800000000080000004000100000002000000010000800000800002000040000000200000000020800000000000004000000000010000040000000100002000010000008000, 0x40000001000000080002000000000084000000000080000000102000000000080100000000800000000010000040000010000200000004004000000200000000001001000020000000010000000000802000000800000004000000100, 0x20000000010400000008000010000000000800000002000400000001000000008040000000400000000010000008010000040000000020000000008020000010000000004000004002000000000800000002000000000400000002000, 0x10000000800000000000200080000800000020000400000000020000000200000010000010100000000000010000010002000004000000200000001000000000000000800100002000000080000000400000001004000000000400000200, 0x100000002000000810000000001000000100004000004000001000000008000000008040000000000010002000000100000001080000000010000040000000010000000100000100020000000200000100020000000200000200000, 0x4000000200000000010000000008000000200000000008000040000000400000400800000004000000000014000000000000800100000000080080000004000002000000000808000000000040000080004000000080000100000000008, 0x400001000000000002000004004000000004000000040001000000000010000800000080000004000000010040000400000020000004000000000020002000000002000080000800000000008040000000400000000800040002000000, 0x2000002000000008000000010000000800002000020000000000080100000000020002000020000000000010000100000002100000000800000004000008000000008010000000040000400000000001000010000008004000000000010, 0x8000000800000000440000000002000400000000800002000000000040000100000004000100000000010000080080000000040010000000400000010000000000500000000080000000400400000000004000200000000040020000, 0x800000000040000200000400000020000080000000020020000000200000000040001000008000000000010000004000080000800020000000000010400000000100000001001000000002001000000000000400000200001001000000, 0x200000080000200000000001000040000000200000010000004000080004000000000200000040000000010100000200000000000200008000100000000004200000000200000000080040000100000000000800020000800000000020, 0x80100000100000000100000000100001000002000010000000000800000002010000000000400000010200001000000000010000080000002000000080000400000020000200000000080000004000000200400008000000400000, 0x80000000080001000000000100004000000008800000000080008000000040000080000000000000000010000400800000000400000000800000080080000000800008000000000020000020200000000020000010000000200080000, 0x20000000000000000000000000000000000000000000000000000000000000000000ffffffe00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, 0x100000800000000004000100000400000000002000080020000000000100004000000000200010000400000000020000800020000000002000080002000000000200008000000000080020000800000000004000008000400000000004, 0x800000800000000804000000004000000004020000000400000000402000000000000201000000002000000201000000001000000000201000000002000200000000400000000401000000001000000001000800000001000000002, 0x100400000000000400000200100000000200000020000200000800000200000000000200002010000000000040000400000020000800010000000004000000002000004000000020004000004000000040004000008000000040000, 0x200000000020010000040000000000400008000000040100000000000800010000000000200080000008000000004020000040000000000080001000040000000001040000000040000000020008000020000000000400008000100000, 0x2000000000200400000001000000800000000100000400000000800000010020000000000200800008000004000000000020000000400100000100000001000000800000002004000000000400080000000000200000200002000800000, 0x20008000000000200001002000000040000000002008000000002000008000000000200000400010000000100400000008000000004000008001000000000020000001000000048000000200000004000000200000010000000800, 0x2000000004000040000080000000100200000008000000080000000080800000000000240000000800000000008000200000800000000040400000000200000008000080020000000000200100000001000000001010000000004000, 0x10020000008000002000001000000400000100000040000010000004000000000000200000100000040000010000004000001000000800000200000100000040000020000008000002000000800000200000080000040000010000, 0x8000000000010001000000800000008004000000000000410000000000200000800000000200200020000000000800080000000008002000000000040008000000010000010008000000040000020000000000410000000000010001000],
  #[0x402000000004000008000000000020000008000010000100000040000000400000000200000800001000002000004000000040020000000200000000000000400001000000002004000000040000010000000000040000080000040, 0x80000000002000010000200020000000000800000001001000000010001000000000000210000000200000010000000080100000001000000000100000020000000400200002000000000800000004040000001000000004000000080, 0x800000010000000008000040000000800004000010000000001004000000040000000000200400002000000020000000000800010008000004000000000004020000000040000000200000010000400200000020000000000040000400, 0x400000000080200000000000800001000800000000800000020000200000000002000000200020000000800800000008000080000000040000800000000008010000000000800010000010000000001008000040000000000100008000, 0x10000000002000100000000000090000000100000004000000000400004000000040000000200004040000000100000000002000400010000000040000000400040000000000200020000000040010000000080000002001000000000100, 0x200100000000800000020004000000000080200000000000100100000000010000000200040000000400080000000100000100000000408000000080000080000100000001000000000004000002000008000100000000800002000, 0x4000040000002000000000400000040001000001000004000008000000000020000000200100000004008000000001000000000040000000000008400000002000020000000001000001000000020002000000000800800000000200, 0x8000100000080000010000040000020000002000000040000020000002000000000200000200000020000080000040000004000000100000080000010008000000000000800002000001000000100000002000002000000200000, 0x40001000000020000400000000010000040000004080000001000000100000000000200008000000102000000200000004000000020000002000010000800000010000000400000008000000100000400000000080000200000008, 0x1000000004008000000000800800000000200000000080080000000004008000000000028000000004000020000000200000000080000800000040020000000000400200000010000080000000020000000200001000000000a000000, 0x8001000000000100000000100020000000400080000000004000400000000008000000200001000020000001000000010010000000200002000000100000001000000000140000000000100000080080000000400000080000000010, 0x4000000000400040000000004000000201000000040000000010000008000000080000000300000001000000004000800000000000200080000000010020000100000000800000000100100000000008000010000000100020000020000, 0x80004000020000020000000080000000020000200000000082000000000100000000202000000000080000400040000200000000001000010000000800004000000100000004000000008000010000000808000000100001000000, 0x1000000000001000001010000000010000080000000008000008020000000001000000000200000004000000400000010000000200000010000000020000080000000880000000080000200000000040000800000004004000000000020, 0x1000000008000400000002000200000010000400000002000000001000000004000000204000000000200040000100000000080080000000020000000040000100000008010000000400000000000800020000020000000020400000, 0x20000200000000002080000000000082000000000100000000200080000000200000000208000000080001000000000001002000000400000004000000002000080004000000000800000080400000000100000040000000400080000, 0x20000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001ffffffc00000000000000000000000000000000000000000000000000000000000000000000000000000000000000, 0x400000000001000080000800000000800008000400000000000200010000800000080000000001000010000200000000000400020020000000000200020000002000100000000000400008000080000000000800002000200000000004, 0x1000000002008000000008000000080200000000800000001020000000010000004000000004010000000000800000000408000000020000000080400000100000000100000000084000000002000000008000400000002000000002, 0x8000000000080000020004000000200000000800002000000000080000104000000001000000000800000404000000000000400200010000000001000800000020000000080000000040800000000020000100000000100080000040000, 0x8000020000002000000000800000022000000000008010000000001000008000200000000800000800000004000000000600000000000100000400000400000002000200001000001000000000400000000100008000000200100000, 0x2000000800000001000000000400000000008080000008000000020000000020020000000000120000000040000000000400010000008000000010040000800000000004000020000010000000010040000000100000000400800000, 0x10000000008004000000100000001000080000100000000000100000400002000040000000008000000080008000000000500000000200000400000001000000080040000000000020040000000008200000000000801000000000800, 0x200000800000000010001000000004000000040004000000200010000000000080000080000000200040000800000000000402000002000000000008000200000400000001040000000400000000002000800008000000000040000000, 0x10000000000100040000000002000000010004000000001000800000200000200000000200020000000008008000000000000400100000000800000040100000000020080000000004000020000400000000000200800000000080004000],
  #[0x40000200000000800000000100000200100000000400000020000000081000000000004080000000002000020000000000440000000800000010000000080000200000008000800008000000000100000000400000040800000010000, 0x12000000100000040000000800000040000010000020000001000000400000000020000002000000800000008000000400000200000400000020000010004000000400000100000001000000080000020000040000004000001000, 0x80000004000000200004008000000400000020000000008000080000004000000100000400000020000000040000000400004080000000800000080000400000020000000400000000800008000000080000000200000010000040, 0x4000004000000002002000000010000010000000002080000000000040040000000800000040000000020002000000000480000000000082000002000000040000000002000200000000200020000000010004000000001000000080, 0x40000010200000010000000100000001000200000000080000000010000100002000000010001000000001000000000400000801000001000000000040000001000000200000800080001000000010000000080000010000000400, 0x100040000400000000001000020000000020000000840000000008000000800000001004000002000000000200000000400400000400000000800000000008000010000020000000000004000004000004000004000008000008000, 0x1000000000200001000080000004000000000002001000000002000800000000008000040040000000000100000080000000401000000080000200001000000000004000040002000000002000000001020000000020000100000000100, 0x801000000000040000400001000000000010000010004000000004000000004000400100000004000000000400000000400000400002004000000008000000000402000000010000000080004000004000000000402000000002000, 0x800000008000000004000020000000400002000008000000004002000000100000000000800000008000000010000000000400040004000010000000000002010000000020000000100000040001000100000010000000000020000200, 0x2000000010000020000000000080000040000400800000002000000000800001000000010000200000400001000000000000400800000004008000000000020200000000000800008000004000040000000002000000080020000200000, 0x200000020000000400000400008000020000000080001000004000002000000010000008000040000000000100000000400001000040000020000000800000800000800000002000200000100000080000000000000000008000008, 0x8001000000100000080000002000000200000100000400000040000020000000002000000400000200000004000000400000000001000000100000100080000008000008000000100000010000008000020000004000002000000, 0x80000080000080000000040000080000000004040000000000800002000000040008000000080000001000000010000000420000040000000002000004000000010004000000080002000000000000801000040000000000800000010, 0x20000400000000000820000000000104000000000040000000400100000000400000000410000000100000400000000000404000000100000008000000004000100000000000001000000100800000000200000010000000100020000, 0x100000002000010000008000000040000000100000004000010000400000000002800000000100000200000080000000000400002000000200004000200000000000800010010000000000010200000000040000001000040001000000, 0x4000000100000000008000010020000000800000000020000100000000200000200400000002000000000042000000000000400080000000040040000002000001000000000404000000000020000200002000000200000400000000020, 0x20000400000200000000210000000000080000000400040008000000080000000008000020000080000000020000000410000008000000100000010000000040001000000040000000008000040000001001000010000000400000, 0x400000040000400000200002000001000000000200100000000000020000010100000001000000004000100000000000400008000010000080000000008000008000000100000200000400000800000400002000008000000080000, 0x2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007ffffff0000000000000000000000000000000000000000, 0x200000002000040000000000200008000800000000002000080001000000000020004000080000000000400010001000000000004000200004000000000100000100004000000000010000400040000000000100004000100000000004, 0x2001000000002000000001008000000010000000020100000000040000000080080000000200000000080400000000800000001010000000004000000010010000000040000000010080000000100000000201000000000800000002, 0x80000000040000800000000080002000000020400000000040020000000100000040000000800000000040001000400000001000000002000000040040000000400020000000000010000010100000000010000040000000100040000, 0x200800000004000000010000000080100000000000400008000008000000100000400000000400200004000000100000000800000000802000000000004000004000004000000010001000001000000400040000000200000100000, 0x400004000000004000040000020000200000800000000000210000000000002000040010000001000000000100010000000000000000400001000010000000002000008000000010040000000200000080000800002000000800000, 0x1000000000010020000000000100800000000080000800040000000010000000400001000020000000000020100000000400020000000000200000400000200800000000800000000010000080008000002000020000000000020000800],
  #[0x80000800000020002000000000800000400000000801000008000000000010800000000002004000000008000008000040000000000100040000000002000010000001000000010100000800000010000000020000002000004000, 0x800002000000000002000000000001001000000000001000000400002002000000000010000100000800000200000000040000200000020000100000000040001000008000000000010000004004000020000008000000000010010000, 0x4000000400000010010000000000400400000000080008000000001000000040000002002000000100000080000002000000000400400000000080100000200000000080000000010008000000001200000000000048000000001000, 0x10000200000080000008000010000004000000200000400000100000008000010000004000000400000800000200000010000040000010000000800000000000400000200000010000020000008000000400001000000400000040, 0x1000400000200000000100000000010000100000100000100000000080400000000080000080002000000000080000002200000000004000000010080000002000002000000000010200000000800000001010000000080000000080, 0x10000000004010000000400000004000040000080000000000080000200001000100000000004000000200004000000001080000000100000200000004000000040100000000000010020000000004100000000000000800000000400, 0x8000000001100000000080001000000002000000040000000800000400040000000200000000200000101000000000100000008001000000020000400000400000001000000000018000000000010000040000000100400000008000, 0x100000020000080000000020000000200000008002000004000000000020000800000800000400010000000000004000020004000000040001000000000020000080080000000000010400000000080000000800200010000000000100, 0x2000000000008000200000004002000000000004001000000020004000004000000000001000010020000000002000020000000020000000040000100200000004000000000000000010000040400000000800000400000000200002000, 0x20010000000000400002004000000080000000004010000000004000010000000000400000800020000000200800000002000000008000010002000000000008000000400000012000000080000008000000080000004000000200, 0x20000001000000008001000000200000001000000008000004000800000004000000004100000000008000000800000004100000020000000000800000008040000000400000000010000008200000001000000100000000008200000, 0x8080000008000000800020000002000000200000020000002000000200000000100000020000002000040000004000000400000080000008000001000000000800000100000010000200000020000002000000400000040000008, 0x4000000040000000001000200000000100020000020000000200000200000000008000020000040008000000000400080000000002008000000000200000400000200040000000000014000000000000800100000000080010002000000, 0x800000100001000020000000000040000040100000000010000000010080000400000008000000010000000008000008000040080000000080000000080020000000200000000010010000010000000008004000000008000000010, 0x100200000000000200000800080000000800000010000800000400000800000000000800008040000000000020001000000010002000008000000002000000001000002000000010002000002000000020002000004000000020000, 0x40000000080400000000000400100000000002040000002000000080000002000000008001000000040002000000000200008000000000080000020008000080000000020000000010000100000400040000000002000000081000000, 0x400000008000000400004000000000020000010010000080000000000800020000020000040000000080000000010000010000100000800000000008000800100000000010000000010000801000000000004000010001000000000020, 0x10000000000002000100040000000040004000000008000000002000000100000200200000000000100001000020000040000000000800010000800000020000000800010000000000010004000000002004000000000800001000400000, 0x8000000000020000040008000000400000000200004000000000100000041000000002000000001000000808000000000000800080004000000002001000000008000000100000000011000000000040000200000000200020000080000, 0x200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001ffffff80000000000000000000000000000000000000000000000, 0x4000000000008001000001000000100000100000000004001000000000040008000000100020000000001000400000000010000010000001000001000400000200000000000080010000000004000800100000000040010000000000004, 0x4000000080080000000000002000000000400000010000008000000200200000010000000800000000100010000000002002000000000400400000020000000200000000090000000000009000000000200020000000008000000002, 0x400000020000200000100001000004000000000800080000000000010000008080000004000000002000080000000001000004000008000040000000020000020000000080000100001000000400001000008000004000000040000, 0x100000001000002008000000004000000080002000002000004000000020000000020100000000000040008000000080000000840000000008000100000000008000000080000080010000000100000080010000000100000100000, 0x1001000000000800010000000000800000800000000400000402000000004000000200008000000004000000011000000000002000000080200000000200008000000000080100000004000000008008000000200000000200800000],
  #[0x40000004400000004000000040000002000400000000100000000020000040004000000020000400000000400000000800001002000002000000000080000002000000080001000100000400000020000000100000004000000800, 0x400000002000020000000200000000080080000000000800004000100002000000200000000400001000000000080000800000000400000040002000040000000040000000088000008000000000020000020004000000000080000000, 0x20000002000008000400000400000000020100000000020000080000400000000002000100000000024000000010000000008000080010000000000400000001000000080000400400000040000080000000010000000800004000, 0x100000400000000100000800000000040010000000008000000100004000100000001000040000000040000000100020000000000208000000000080002000400000000000080004000000400000004010000040000000000400010000, 0x80000100010000000020000002000000004000020040000000000080040000000008010000040000000040000200000000200000200000000008000008000004000000080000804000000080000004000000008000020000001000, 0x10000000000800200000000000120000000040000001000000000800001000000080000000400008010000000200000000004000800004000000080000000800080000000000080040000000010020000000100000004002000000000040, 0x10000400000020000010000020000001000000400000800000040000010000020000001000000800001000000080000020000080000004000001000000000000800000080000020000040000002000000800000000000100000080, 0x200000200000000000800080004000000000010000200008000000000100002000400000000002000200008000000000020000400020000000000400010000010000000000080008000200000000000800010000400000000010000400, 0x20000000040008000000040000008000000040008000004000000020000000100800000000040000000200000020800000000020000004000000020800000001000000000082000001000000008000000000200000041000000008000, 0x10000080000002000000000200200000400000000100000001000008000000002000010000001008000000000008400000000100001000000010000008000800000000000080002000000020800000000800002000000001000000100, 0x80000004000000000200002000000102000000000080100000000800000001000002000000000202000002000000008000000040000000200100000000100100000000000080020000800000000080000000400000800200000002000, 0x40002000000000001000004000000010200000004000000400000010000080000008000000200000000400001000040000080000000000100020000000004000080000000084000000002000200000000004000000408000000000200, 0x800008000100000000008000000200800000000001000000080400000000400040000000080020000000000040000200000000000400000000202000000000800000000081000000080000000040000400000020000000040200000, 0x80008000000004000000000800100000002000400000000020002000000000200000008000008000100000008000000400400000001000010000000800000040000000000a0000000000080000200200000001000000040000000008, 0x200020000000040020000000800000000002000002000040000000800000200000001000000000020000800000004000100000010000000000010000040000010000000080000200008000002000000040000800000800002000000, 0x8000000000200040000000001000001000020000010000000000208000000000004000004000004000100000000004000400200000000010008000000200000000400000000080400000000200001000040000000080000400000000010, 0x2000000001000000010000000400000020008000080000020000020000000000800000040080000000000080100000000100000080000000800800000000002020000000000080200002000000004000000001000001000010000020000, 0x10000001000000000004000008000004000040000200000000800000020010000001000000000001000800000020001000000040000000020000008000000100020000000000c0000000040000010000000002000000100002001000000, 0x8040000004000002000010000001000000800000010000001000000800000000080000010000008000020000002000001000000040000004000004000000000400000080000040000100000010000008000000200000020000020, 0x800000000010000080080000008000000000008000040000010010000000000010000400002000000000800000200001000008000000800000000100001000040000000000080080000020000100000000000100000080080000400000, 0x2000010000000004040000000080000000100200000000200000000404000000000800000000404000000004000000008010000000020000000040000000000100000000080800000000800000001002000000002000000008080000, 0x2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001ffffffc000000000000000000000000000000000000000000000000000000000000000000, 0x10000000010000004000000000401000000000080000100000000080020001000000000001000800001000000000800200000000002080000000000004002000010000000001000080000000200000080020000000010008000000000004, 0x8000200000000020000004000040000000020010000000000110000000001000000008020000000004000200000004000000000400040000000006000000000100000004002000000000020010000001000010000000010000000002, 0x4000000000100080000000001000000402000000080000000020000010000000100000000440000000400000008001000000000000000020000000004008000040000001000000000200200000000002000020000000200040000040000],
  #[0x100000000200000001000000080020000800000200000000001000080002000000080000000008000000208000000002000000040000800000000004000200000010000000000200000000008000800004000000000100004000100000, 0x200040000000080040000000200000000004000004000080000000200000400000002000400000040001000000008000200000004000000000004000080000020000000100000080002000004000000010001000001000000800000, 0x4000020000001000000000200000100004000004000002000020000000000010000000800080000002004000000000800000000220000000000004200000001000010000000000800000800000010008000000000002000000000800, 0x80000400008000000080000001000000002000010100000000000040100000000020008000020000000020000100000000100000100000000004000020000002000000200000402000000200000002000000004000080000000000, 0x800080000000010000000110000000010000000200000000204000000004000004000000000800000800004000080000004000000004000000004040000000004000020004000000000005000000000040000000804000000004000, 0x400000004000000400010000400000000800001000000004001000000040000800000000200000100000800000400000000000800001000000004001000100000080000001000000000080000000800001000002000008000010000, 0x20000000008200000004000008000000000400000001000200000004000000020100000000000000000040000004040000020000000080000000004010000008000000002000002008000000000400000008000001000200000001000, 0x2000000000040000000800020000100000200000000000480000000002000400000200000000001000008000000400001000002000010000000000004000100000000800800000800000010000000004200000000020000400000000040, 0x100002000002000000000004000004000000020000000000800000800000004001000000010000010002000000010000010000000000800000004000008000080000100000100000100000100000100000000000040000040000080, 0x10400000020000008000020000001000000400000004000000200000080000000004000000400000100000200000010000004000000080000004000002000800000080000020000040000002000000800000008000000800000400, 0x1000000000800010000000002000000080000200800000020000000000010008000000800002000000000400000010000200100000008000000000004020000000400002000000001000000040000100080000002000000000010008000, 0x1000100000400000000200000000020000040000040000040000000100800000000100000100004000000000100000004080000000008000000004100000004000004000000000020080000001000000000420000000020000000100, 0x200002000000000008000800000002000000100002000000800008000000000040000040000000100020000400000000001008000001000000000004000800000200000000820000001000000000008000400004000000000020002000, 0x8000000000001000100080000000000200400000000002001000000100000002000020000000020002000000100000000008000800000002000000004004000000001000400010000004000000000200000000208000000000200000200, 0x40000020000000202000000004000080000040000000000400040000000200000400080000008000000040000000400000008000000400000004800000002000000200000004000000010000001000004000400010000000200000, 0x40000000010000004020000002000000008000000000800100000800000020000000200000004000800000080000800000000010000200000000004000010000000420000000008000400000000040000100040000000001000000008, 0x800000000080000400000100000008000100000000008008000000400000000080002000010000000000020000008000100001000040000000000004000000000040000000400400000004000400000000000800000400002002000000, 0x400000004000000200010000000000010000008008000040000000000400010000010000100000000200000000040000040000080002000000000004000400080000000040000000040000400800000000002000040000800000000010, 0x10000000002100000000040000000040020000000020000008002000004000000000080004000000080000001000000020040000000000200000005000000000008008000000010000008000020000000000100100000000080020000, 0x2000001000000002000008000800000000010100000010000000008000000008008000000000240000000010000000000800020000010000000004080000200000000008000040000020000000020010000000200000000101000000, 0x21000000040000001000000080000002000000080000002000000080000002040000001000010000000002000000080000400000000100000004000040020000100000008000000001000008000000200000000080000400000020, 0x80000800000000040000000800000800040000000400000400000000020200000400000000040000000080000080020000000200000400000000004400000800000000010000000100000100040000000080000080000000008400000, 0x8008000000800000400000010000001000000800000010000001000000800000010000002000001000000020000002000001000000040000004000004400000040000040000000800000080000040000000800000100000080000, 0x200000000000000000000000000000000000000000000000000000000000000000000000001ffffff80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, 0x8000000020000000002000200000000010001000800000000020002000000000040400000000000080040000000200000100010000000100000400000000010100000000004000002000000010008000004000000020004000000000004],
  #[0x100000001000000080100000000000210000000004000020000001000000000080008000000000a0000000000020040000000400004000000001000000100002000000001000400000000080100000000040040000000004000000002, 0x40000000400010000000040020000000000400000002010000000000400000004002000000000088000000000080001000000001020000000800000000200004000080000000000080000004010000000400000010000000400040000, 0x4000000008008000000400000040000000008000200000000800800001000000000080000000080020000000009000000000200008000008000000000002000020000800008000000080000000200000004000002000000100100000, 0x1000000400000000000200000400000200002000010000000040000001004000000080000000000080200000008000080000002000000001000002000000008001000000000220000000020000040000000008000000400001000800000, 0x2000000040000000040080000000010000100000000020000800000000100000002100000000000080100000000010800000000004000020000020000040000080000000200000000400000008000080010000010000000000040000800, 0x80000008000000000400004000000044000000000100040000000200000002000004000000000084000004000000002000000010000000400200000000040040000000000100040001000000000100000000800001000400000000000, 0x40000000000800000800080000010000000000402000000000020000020000010000200000000000c0000000000004000800100000000400000010000000004000002020000000100000000400020000000001000400000000020004000, 0x8000000002200000000020002000000004000000080000000200000800080000000400000000080000200400000000200000002002000000040000000000800000000400000000022000000000020000010000000200100000010000, 0x200001000000000004002000000001000000080001000000400020000000000100000100000000080010001000000000000804000000800000000010000400000800000000410000000800000000004001000002000000000080001000, 0x400000000010000010040000000020000000200100000000000080004000040000000010000000080004002000000100000001000000000100008000200000000200004000000000100200000002000000000200100010000000000040, 0x40010000000200000008000000100000002000008004000010000000200000000002000000080001000100000400000040000000200000004000000800008000100000004000000010000001000000020000000100000010000080, 0x800100000000100000000200800000000800000000880000000080000000080000040000000080400000040000000040200000000040000000040400000000008040000000080000000040200000000200000000040200000000400, 0x10080000004000001000004000000200000080000100000008000002000000000000800000080000020000040000002000000800002000000100000080000100000010000004000008000000400000100000200000020000008000, 0x20002000000040000000000800004000000010400000000008000000040010000001000000000082000000080000200000000000000000040080000001000000010000020000800000004000000010080000001000000010000000100, 0x20000020001000000000080000080400000008000000200001000000000400000200000000080000080200000000020080000040000000000800002000000000800008000000200100001000000040000000008000080000002000, 0x200000800020000000100008000000800000000010000000400000020020000000008000000080008000004000010000000020001000000000081000000020000010000040000000000200000000800000400040000040000000200, 0x10000000000001000400020000000100002000000020000000001000000080000800800000000000080000800010000020000000000400008002000000010000000400008000000000040002000000008002000000000000000800200000, 0x1000000040000001000080010000000040000002000000000100400000000200000004000000081000000002000008000020000000000810000000008000200000000040000001000000800080000000000108000000008000000008, 0x2000002000000000800010000200000000020040000020000000010000000010010000000000090000000020000000001000040000004000000008100000400000000002000010000040000000040020000000080000000202000000, 0x800000001000002000000002000400000000100000800001000000000200800000040000000000080080000000400004000000000200000081000000800000000004000000000008008000000000002000080000004008000000000010, 0x80800000000800004000000008000010000000004000004000000010400000000001000000080800008000000000080008000000010000000200004000000080001000000020000000020000001000002020000002000000020000, 0x100000004080000000000100000800020000000040008000000040000100000200000000000080000400000800000008000080000080000100002000000000000400000800000800001000000800000800000800001000001000000, 0x400200000400000000800000000400000004000001000010000020000008000000020000000080000100001000000400000800010000004000000080000000040000100000200000400000800000008000000000800000008000020, 0x8000200000020000000000080000008000004000000080000008000004000000000400000080000040000100000010000008000000200000020000020010000002000001000004000000400000200000004000000800000400000, 0x100000004000100000000001000002000080000000000400100004000000000020008000000000080002000800000000004000100080000000000400020000000001000080002000000000100004000100000000000080002000080000],
  #[0x20000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffe00000000000000000000000000000000000000000000000000000, 0x800000000400400000000000800000040000200200000080000000000080000400010000000004000020000008000040000000008000000800004000040000000000200400002000000800000000000800800000200002000000000004, 0x20000040000000200000002000000200040000000200000100000000800100000000100000001040000004000000000100000000800000104000000000200000000208000000080000040000000001040000004000000040000000002, 0x200000200100000000800000000010000010020000000004000001000001000004000000100000000080020000800000020000000000080000100000000000000200001000000800010000000200000200002000010000000040000, 0x10000010000000000802000002000000000800008000000040000000010000040000004020000000000802000000000800000000000080000020000080000000000200010040000004000000004000000000800004000000400100000, 0x100000010040000000000080000400010000000100020000000100000080000800000000000200001000000400000004000200000040000400001000000000000200000400000400000800000400000400000400000800000800000, 0x80080000000100000008000000020000100000080000000400200001000000080000100000000000401000000001000001000000000040000020010000000000200004000000200400000020000100000000080000008000000800, 0x20000040002000000000100000100800000010000000400002000000000800000400000000100000100080000000040100000080000000001000004000000000200002000000080200000400000010000000002000020000000000, 0x8000000200000000004000010000100000080000000040040000000000020000008000010000800000000200002001000000000000240000000800000000800000000202000000020000008000200000000008001000000000040004000, 0x1000004000080000040000000004000000002000020010000000020000000010040000000020000010008000000000010000000401000000000800000004000000200800000400000000040040000000100000001004000000010000, 0x800800000000020000200004000000000008000008002000000002000000002000200080000002000000001000000001000001000001010000000020000000000200000000040000000200002000002000000000201000000001000, 0x80000000001000008000100010000000000400000004004000000008004000000000000808000000100000040000000200080000000800000000400000010000000200100008000000000400000002020000000800000010000000040, 0x2000000000080000001000040000040000400000000000900000000004000800000400000000000400002000000800000400004000004000000000008000040000000201000001000000020000000008080000000040000100000000080, 0x10000001000000000000400020000200000008000800000000008000000400000020000020040000000000020000020004000008000000400000002000200000000000200200004000000100000000800000000408000000000100000400, 0x42000000020000000000200010002000000001000000000100000200004000000080001000000200000000004000008000010010000000000200100000000000200008000000102000000100000004000000010000002000008000, 0x10000100000040000000000008000002000000800000200000080000020000008000002000001000000400000100000040000020000008000002000000000000200000100000040000010000004000001000000800000200000100, 0x4000000008000008000000000400800000000020004000000000200040000040000100000000008000008000000080000080010000000008001000000000080000000200080010000000004000800000000000140000000000010002000, 0x2000000020200000000400000000801000000002000000002020000000008000000001010000000040000000040080000000100000000202000000001000000000204000000008000000008010000000020000000040400000000200, 0x400000100000001000000080000400000000004000002000800010000000000100001000004000010000000004000000002000002000010000100000000002000000220000000002000000100000100200000000000400004000200000, 0x1000000000002000002004000000020000100000000010000010008000000002000000000400400008000000800000020000000080000004000000040000100000000300000000100000080000000010001000000008008000000000008, 0x100000000800004000010000000080000000040000001000020000800000000004200000000200000080000100000000000800004000000400008000400000000000200020020000000000020080000000010000000000080002000000, 0x8020000010000001000008000004000000400000008000004000000400000000040000040000004000010000008000000800000020000010000002000000000200000200000020000080000040000004000000100000080000010, 0x200000000004000400008000000000080001000100000000000800010000200000000008000000020000000000100002000200000000002000040000800000000000200040000800000000004000080008000000000080001000020000, 0x4000400000000080000004000002000000080080000000001001000000000200002000000000800800000000010010000000400002000000080000000020000000240000000010008000000001000000000200020000000009000000, 0x40000000008000010080000001000000020000000000400080000400000010000000800000002000400000200000400000000040000100000000010000008000000210000000004001000000000020000080020000000000800000020],
  #[0x400001000000800000001020000000004000040000000000080000042000000020000000010004000000000008000020002000000200000000080000400000000200000800001000002000008000000040010000000200000400000, 0x8000002000000000220000000001000200000000400001000000000100000080000002000080000000040000200200000000020008000000200000008000000000280000000200000001001000000000002000100000000020080000, 0x2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffe000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, 0x2000000100000000000200400000002004000000000001000004000008000080000000800001000000000800000002004000040000040000000000080000200000002000040010000000200000000010000100000080001000000000004, 0x40000004000000000408000000800000002000000008000000408000000000800400000000010000000200000002200000000800000080000000200040000000020004000000010000000800000002200000002000000080000000002, 0x10000000200000000008000008000020000000008000000401000001000000020000100000000040000010000000002000800200000000000200400000000040400000000020000001002000000000001000800000000400020000040000, 0x400002000001000000002008000000001000080000000000100000084000000008000000020008000000000002000040004000000400000000020000800000000400001000000400004000002000000010020000000400000100000, 0x800000000020000100000200000010000040000000010010000000800000000100004000020000000000040000002000200000400080000000000008200000000080000000800800000008000800000000001000000100000800800000, 0x8000010000000002000800010000000000040000000800008000040000400000002000002000010000000000003000000000100000002000001000000008000800000000000000100002000000000840000000001000800000000800, 0x20000000004100000010000020000000000200000004000800000002000000010080000000800000000020000002020000010000000040000000010008000020000000008000008004000000001000000004000000800100000000000, 0x41000000080000000000800008001000000004000000000080000800002000000040004000000100000000002000004000040008000000000100080000000000800004000000088000000080000002000000040000001000004000, 0x4000000000040000040004000004000000000100800000000001000001000004000010000000000220000000000002000400080000000200000008000000002000001010000000080000001000010000000000801000000000080010000, 0x1000000008000400000000010000000010008000100000004000000000040000080200000000000800002000000002008000000002001000008000000004000000100008000000000200000008100000000080000400000000400001000, 0x10000020000000800000000400400000800000000040000002000010000000004000020000000402000000000002800000000200002000000004000010000200000000000100004000000041000000001000004000000002000000040, 0x100000080000040000000080000000800000020001000002000000000010000400000400000000040000000000002000010002000000020000800000000010000040040000000000041000000000200000000400100008000000000080, 0x102000000000004001000000000100000004000800000040000004001000000020000008000000000080000002002000000008000004002000000020000080000080000000400000000020000020000000100020000040000000400, 0x2000000008000080000020000000040400000010000000100000000100200000000000480000001000000000002000080001000000000080100000000400000010000100040000000000080200000000400000000004000000008000, 0x200000002000001000001000100000000400000200020000010000000040000040000100000000800000000002000008000004000100000002000002000002000000010000040000800000400000008000000000040000020000100, 0x10800000200000080000000200000080000020000008000002000000800000000008000004000001000000002000000800000000000100000040000020001000000800000200000000400000100000040000010000008000002000, 0x400000000400004000000000080040002000000000020000080004000000000008000004000080004000000000002000100008000000001000080000800000800000000002000100000400000000004000200000800000000010000200, 0x4000000010010000000100000080000000010000400000000200200002000000000100000000100040000000002400000000080010000010000000000004000008001000002000000100000000080000008000004000000200200000, 0x8000000000100020000000004000004000010000008000000000820000000000002000002000002000080000000002001000100000000008004000000000000000200000000201000000000100000800020000000200000200000000008, 0x80000400000000200002000000000020200000002000000010000000200000020000200000008000400000000002100000000000400010000010001000000010000000400000000800000004008000080000000002000000042000000, 0x80000001000010000000202000000100000200000000400000020000000200001000000100000008000000002000020000001004000000200002000000100000002000020000000040000000400000020000000080000100000010, 0x1000040000000020000000101000000004000000002100000000080000000040000010040000000200000000002040000000020000000401000000001000000400000000408000000010000000040100000000008000000008020000],
  #[0x8000800000400000040000001000000800000080000200000100000010000000001000001000000100000002000001000000200000800000400000080040000020000004000000080000040000004000010000010000001000000, 0x800000200002000040000000000080000080040000000020000000020100000800000010000000020000000002000002000010020000000020000000100008000000080000000020020000020000000002008000000010000000020, 0x200000000080008000020000000000200020000000100080000000000400008000000000800200000004000000002010000020000000000040000800100000000004100000000020000000010004000010000000000200004000400000, 0x20001000000000800000000000400000002400000040000000400000001000000080000400000000400000002080000000000800800000040000400000004000000200000002000000200000008000000240000002000000080000, 0x20000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003ffffff000000000000000000000000000000000000000000000000000000000000, 0x1000000000040000100002000020000000000010000040000200004000000000002000008000200000800004000000000002000040000400001000000000001000020000100000400002000000000008000020000100000800000000004, 0x80000000010100000000010000010000000100008000008000000080000000004000001080000000008000008000000010004000008000000080000000001000002100000000002000002000000020008000008000000020000000002, 0x20000100000000001040000000000041000000000080000000800040000000800000000820000000200000800000000000808000000200000010000000001000040002000000000400000201000000000080000020000000200040000, 0x400000400000000800000040000200000000002000001000400008000000000080004000002000040000000002000000008000008000008000400000000001000000810000000008000000080000080100000000000200010000100000, 0x800000002010000000004000008002000000002000000100000000040800000000010000000000000100100000000800010000000800000000800000001080000000001000004000001000000000a00000000080000000100800000, 0x800000004000000010000080000000200001000020000000002001000000080000000000400800004000000040000000001000020010000008000000000001008000000010000000080000020000800080000040000000000080000800, 0x100000000001000040000000408000000004000100000080000000000200010000000004010000000001000001001000000000400000004000100000000001004000000004001000000100000000001000100002000000000020000000, 0x1000008000020000080000000001000000004000008020000000008000000020080000000040000020002000000000020000000802000000001000000001000000401000000800000000010010000000200000000008000000004000, 0x80002000000080001000000000400000200000000404000020000000000008400000000008002000000004000004000020000000000400020000000001000008000000800000040080000400000040000000010000001000010000, 0x400000200000000800000100040000080000000100001000000000800200000002000100000000040000000020100000080000000020000000200000001020000020000020000000000040000010000000100200000000800001000, 0x2000000100000200000000804000000100000000002000000202000000001000800000001000000000040000800002000000000201000000002000000001000800040000000001000400000004000000004020000000080000000040, 0x8000002000000000000200020000000080000040080000000080000200000020000040000004000000004000020000020000000001000080000000400000001200000000000400080000000008800000000040000002002000000000080, 0x40000800000000002000001000000020400000001000000800000020000100000010000000080000000800000400010000100000000000200040000000001000100000000108000000004000080000000008000000110000000000400, 0x4000000000020000020010000002000000000080400000000004000004000002000008000000000110000000000008001000200000000100000004000000001000004008000000200000000800040000000000400800000000040008000, 0x20040000200000008000000002000010000000400000000080000400000010200000008000000400000010000000400000010000000800000020000001100000000000040000000008000000200001000000000400000010000100, 0x8000000080040000000008000400000008000000004000040000000022000000000080000002008000000000010040000000800080000000008000000001040000000040000000800040000000004002000000000044000000002000, 0x10200000080000004000010000004000000200000002000000800000040000000002000001000000080000100000040000002000000040000010000001000400000200000010000020000008000000400000004000002000000200, 0x201000000008000000000000000100040000000000800010000010000000040000800000000800080008000000200000001000000001000800000000001000001000008000000020000400000400000800010000000400000200000, 0x200000020000400000000002000080000000400000020000001000100001000000000400000010000000020200000080000000000000010000200000000001400000000080000000100010000200000000001000040001000000000008, 0x40080000000004000000081000000000800010000000008000000080008000100000000100020000000000200008000000080020000000000080000001000080000800000040000000100000002000000204000000100002000000],
  #[0x100000400000400000400000800000800000800000000000100000100000100000200000400000002000400000400000002000000000100000100000001002000000020000020004000000020000020000000001000000008000010, 0x8010000001000000100000020000002000000200000020000002000000200000020000004000000400000040000004000000400000080000008000001800000080000010000001000000100000010000001000000200000020000, 0x10000000000008002000000800000004000200000000010040000000000010004000020000000000400100000000080000100040000000040010000000000001001000004000000000200800000000040000010000000080004001000000, 0x10000001000000000420000000000800000008004000100000000001000400000001000000020001000001000000000200000004040000000000040000001000200000002002000000000004001000004000000400000040000000020, 0x4000000004004000000200000100000000020000800000000400400004000000000040000000200010000000004800000000100004000004000000000001000010000400004000000200000000100000002000008000000400400000, 0x2000000000800000008000000200000010020000040000010000010000000000400000100040000000000200080000000080000200000002002000000000001010000000000200100008000000002000000000800000800008000080000, 0x20000000000000000000000000000000007ffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, 0x800001000000001008000000001000000001008000000800000000804000000000000402000000004000000080400000000400000000402000000004000400000000800000000800400000000400000000401000000002000000004, 0x100002000000000010000400000200000000001000040010000000000080002000000000800040001000000000010000400010000000001000040001000000000800020000000000200010000400000000002000004000200000000002, 0x20000800000002000010000000200000001200000100000000200000004000000040000000000001000000008200000000000402000000020000200000002000000100000008000000100000004000000120000001000000040000, 0x2000040000000000210000000008000000001000100000010000000020040000001000000004000002000200000000010100000000002010000000010000004000000000804000002000000000002000200000020000000080100000, 0x40000000040200000000000200080000000001100000001000000040000001000000020004000000020008000000000100004000000000040000080020000040000000010000000040000080001000020000000008000000040800000, 0x100800000000008002000000000040000001000200000080000001002000000008000010000000000100000004004000000002000008000800000008000100000100000000800000000040000040000000200040000080000000800, 0x2000000000010000400000001004000000000001002000000008001000001000000000002000020040000000004000040000000040000000080000200400000001000002000000000020000010800000001000000800000000400000000, 0x200000000400000000400200008000000000001010000004000000000010000200040000000001000400000000800000002000200000000200008000000000080000000008000200000002000000010100000040000000000200004000, 0x8000008000000800000800000010000001000000800002000000200000100080000008000008000000100000010000008000040000004000002000000000400000080000040000000800000080000040000100000020000010000, 0x10000100000000040000004000020000000001400000000000400800000008000800000000080000000020020000000008002000000000801000000000800010000001000000000080000400000020040000000000084000000001000, 0x40008000000100000000000000080000001000020002000008000000800000000001000000200000800080001000000020000000100000010000000400020000080000002000000040000000800000010000000400000008000040, 0x1000000000100000800040000002000000000001004000000001000400000000020000100100000000000080000200000001000800000040000100000800000000002000020008000000008000000000810000000010000400000000080, 0x20000000001001000000008000040000000001040000040000002000000000004000800000008000800000000100008000000100010000000000100040000000200000000440000000001000040000000001000000208000000000400, 0x1000010000040000020000000002000000001000010008000000010000000008100000000010000040004000000000040000001000800000002000000002000000800400001000000000020020000000080000000810000000008000, 0x8000000004008000000100000000400000001800000000400004000000000400020000080000000200002000000001000000000200010000000040000040008000000001000010000000008080000000100004000000000800000100, 0x80000200004000000040000004000000001000008080000000000100080000000010020000010000000010000080000000080000400000000010000010000001000000100001008000000100000008000000002000040000002000, 0x4000000002000400000000000100010000000001000080000000090000000400000000200000000400080000040000020000000000820000000400000000020000010000040000400001000000004000000008002000000000100000200, 0x10000080000004000002000000020000001000000400000800000040000010004000000400000100000001000000080000020000080000004000002000800000040000020000000200000010000004000008000000800000200000],
  #[0x400400000100000001000000000800000001000002000020000008000010000000008000000100000200000400000800001000004000008000000100000000080000200000080000800001000000002000000001000000010000008, 0x8000000004000010000000000410000000000001000800000004000002000200000000400040000000000041000000000020000010000000100080000080000000100010000000000400080000000008000800000000040004002000000, 0x10000000000020000080004000000000100000001000400020000000080000100000000080000200004000000002000800000000000001000000000400000008000040000004010000000000004002000200000000200000100000000010, 0x40010000000002000000000a0000000000001020000000000100020000020000200000000002002000000800000000200000008000020000001000000080000004004000000002000020000200000000000800080000000020020000, 0x200080000000020080000000400000000001000001000100000000400000800000004000800000010000400000002000080000008000000000008000100000008000000200000100004000008000000020000400002000001000000, 0x80000020000020000000080000100000000001080000000000200004000000080010000000100000000400000020000000840000080000000000800001000000020000000000100004000000000001000400010000000001000000020, 0x400000200000002000000020000800000000001000004000200020000000000040002000001000020000000008000000004000004000004000200000000004000000408000000004000000200000200080000000000100008000400000, 0x800000000002080000000800001000000000001001000000040000100000000002400000000000800008000000040100000200000000200000000020000200200000000002000020000100000000100000004000000000010000080000, 0x200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003ffffff80000000000000000000, 0x2002000000000800000002010000000020000000008040000000080000000100100000000080000000100800000001000000000404000000008000000020020000000010000000020100000000200000000080400000001000000004, 0x200000001000020000000000800020000400000000001000040004000000000010002000040000000001000040000800000000002000100010000000000080000080002000000000040001000020000000000080002000400000000002, 0x1000000800000000080000400000080000200000000000800000400000800040000000004000020020000000010000000020000000280000000004000100000080000000000400002001000000000800000000080000800010000040000, 0x80200000200000000200000000040002000004000020000000000200000004020000000000800000020080000400000000020000020000000800000100000800000040000080000000100000008000000080800010000000100000, 0x40020000000008000000102000000000200020000000010000000100010000040000000200040000000000080002000000100040000000000020000002000100001000000010000000200000004000000088000000200000800000, 0x80000000800008000008000004000000008000000000400004000000080000200000010004000000040000400000000008000000000040004000000000400004000000002000400000020001000000000000080000108000000000800, 0x400000100000002000000080100000040000000080004000000000400800000001000080000000020000000010080000200000000080000000100000004010000010000010000000000020000040000000080100000002000000000, 0x200010000000400010000000000204000000080000000400000000040000002000080000008000000040000400000400008000020000000100000000010400000004000002000000000040000020000000080008000008000004000, 0x20000000080010000000080000010000000080010000001000000008000000040200000000010000000080000041000000000040000008000000041000000002000000000104000000400000002000000000080000082000000010000, 0x40000000040000040000000002004000000000100020000000008001000001000000800000000040000040000002000002000400000000040008000000000400000008002000400000000020004000000000000a0000000000008001000, 0x8400000040000004000000800000080000008000100000010000001000000000800000100000010000001000000100000010000400000040000008000000004000000800000080000008000000800000080000000000200000040, 0x400000000004000004080000000008000000400040000000000100001000080000000020000000100008004000000200000000400000000200010000400000000400000000000000200080000004000000000080200004000000000080, 0x8000000000002000200020000000000400800000000004002000000040000004000008000000040004000000200000000002001000000000800000008001000000002000800020000008000000000080000000082000000000400000400, 0x10000000000200080000000004000000020001000000002000200000400000400000000400008000000002002000000000000800200000001000000080040000000008100000000008000040000800000000000081000000000020008000, 0x8000000400000002010000000400000040002000000100000000100000000200000010000020001000010000000100000000800000000804000000008000000400080000000001040000000001000000000c0000000080000000100, 0x40000040000000100000010000001000000008400000000001000000010200000000000810000000080000004000000004000008010000000002002000000200000000001000100000200000008000000000080001000100000002000],
  #[0x101000000000010000800000000080000002000400000100000002004000000010000020000000000200000008008000000004000010001000000010000040000040000001000000000010000010000000080010000020000000200, 0x800000000008000040040000020000000000020000100000008008000000000008000200001000000000400000100000800004000002000000000400004000100000000000200200000010000080000000000080000040040000200000, 0x10008000002000000100000002000000800000040000080000020000001000400000100000010000000100000040000002000008000002000000200000000010000008000000400000004000001000000080000200000080000008, 0x4000100000000020000001000004000000100100000000002002000000000400004000000001001000000000020020000000800000800000020000000008000000480000000020002000000000400000000080040000000012000000, 0x100000000010000000400000001000002000000000200000800020000000000080000008000000408000000020000000080080000000000040001000080000008000000400000001000008000040000000000080020001000000000010, 0x20002000000001000008000000800000004800000080000000800000002000000100000800000000800000004100000000001001000000080000000000001000000080000004000000080000002000000090000000800000020000, 0x2000000000400100000002000000200000000040000800000000200000020008000000000400000002000008000000000040000000800200000200000002000000200000004008000000000800100000000000080000400000801000000, 0x1000000020000000800040008000000100000001000000000080200000000800000002000000200800000008000004000010000000002008000000020000800000000020000000800000400200000000000084000000004000000020, 0x8000080000001000000000400000011000000000020008000000004000020000800000000400000400000002000000001100000000000400000200000200000001000100000800000800000001000000000080004000000100400000, 0x10000000001400000000020000000100010000000010000020001000002000000000040002000000200000000800000010020000000000100000010800000000020020000000040000004000010000000000080080000000040080000, 0x20000003ffffff800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, 0x1000000000810000000010000000100400000000200000002008000000020000001000000008020000000001000000000802000000040000000020000000040000000200000000108000000004000000002000800000000800000004, 0x400000000000800040002000000000400020000200000000000800008000400000040000000000800040000100000000001000010080000000000100010000001000080000000001000004000200000000000400008000100000000002, 0x10000000000a0000000008000000008000800000000800001000400000100000000010000100000010000000040000004001000000000040000000a000000000010010000000020000002000040000000000200200000000020040000, 0x10000000000000800200080000000080001000000010000000004000000040000400400000000000200000400040000010000000001000004001000000008000000200020000000000020008000000004008000000001000002000100000, 0x200000000000802000000008000000010100000400000000000100002000040000000001002000004000000000020000400000040000080000800000000020000008000400008000000000101000000000100000000000040000800000, 0x8000000000000800400040000000000800200000000001004000000080000001000010000000010008000000080000000004000400000001000000010002000000004001000040000002000000000100000000104000000000100000800, 0x2000000000840000000800000000020000400000800000000080800000000200000008000040000200000000200400000004000040000000020000000080000001008000000100000000040000800200000000000202000000000000, 0x8000000000c00000000040004000000001000000100000000400000200100000000800000000100000080800000000080000004000800000080000200000200000000800000000044000000000040000020000000400200000004000, 0x2000000000000801000010000010000000000020000040000100000200000000080020000000002000020000010000100000000000000000200002000800000000080100000000000080000200000400004000002000000000008010000, 0x8000000800000400000080000200000100000010000000200000100000010008000004000000800002000001000000100000004000002000000400000000040000040000004000010000008000000800000010000010000001000, 0x200000000800002000002000040000000800000400008000020000000080000080000040000001000000000004000002000008000200000000800004000004000000020000010001000000800000002000000000080000040000040, 0x4000000000000800100020000000004000004000000000420000000000024000000002000000100000000100000040002000008000000000108000000040000010000000008000002000000080080000001000000004001000000000080, 0x400000000800080000000400001000010000020000010000000400000000040000200000000010000004000000000008040000000000040008000000100800000002000002000000000008000002000004000040000020000000400, 0x20000000800010000100000800000000008040000000008000100000800000000004000200000000048000000020000000002000020004000000000800000002000000100000800800000010000100000000020000001000008000],
  #[0x80000000000800004000400008000000000200000002002000000020002000000000000420000000080000020000000100200000002000000000200000008000000800080004000000001000000008010000000400000008000000100, 0x100000000000800020000000220000000002000080000040000000000800008000000002008000000000800000800800000001000000010000400000000004002000000002000800000080000000000800080008000000000080002000, 0x20000000000800800000000000100000000004100000100000001000000000002000400000004000400000000080004000000080008000000000400100000000800000001020000000000800020000000000800000104000000000200, 0x40000000000880000000200000020000000080008000080000000001000000020000080000000440000000400000008000000000200002000200000001000020000000100000000400000020400000000040000080000000010200000, 0x80000000800008000000801000000080000800000000200000010000000800004000000080000004000000008000010000000810000000100001000000080000000000010000000020000001000000010000000040000400000008, 0x10000000800000200000100000040000010000004000001000000400000100000040000020000008000002000000800000200000100000040000020000008000004000001000000400000100000040000010000008000002000000, 0x1000000000000800000808000000008000040000000020000020010000000004000000000800800002000001000000040000000100000008000000080000040000000440000000200000100000000020000400000002010000000000010, 0x800000000000820000001000002000000000002002000000080000040000000004800000000001000002000000010200000080000000400000000040000400400000000004000040000200000000200000008000000800004000020000, 0x800000000804000000001000010004000000004000000040000000080200000000020000400000000200200000001000020000001000000001000000002100000000000400008000000400000001080000000100000000201000000, 0x4000000000900000000020000400002000000000000800400000000010002000100000100000000001000000100080000000020000000800010000000200000100000000800400000000010002000020000001000000080000000020, 0x100000000800001004000000002000000040001000001000002000000010000000010080000000000020004000000200000000420000000004000080000000020000000200000200040000000080000200040000000400000400000, 0x40000000808000000004000200000800000000080000800000004000000008200000010000000010000008000000020000800000000090000000000010000400000010000080000000004000010000001020000000800000080000, 0x20000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001ffffffc00000000000000000000000000, 0x20000080000000400000004000000400080000000400000040000000200040000000040000000410000008000000000200000001000000208000000000400000000410000000100000010000000000410000008000000080000000004, 0x800000000200200000000000400000100000800800000040000000000040000200008000000002000010000004000020000000004000002000010000100000000000801000008000000400000000000400400000100001000000000002, 0x81000000001000008000000010000020000000001000001000000020800000000002000000101000002000000000100002000000004000000400001000000100000400000040000000040000000400004040000000800000040000, 0x8000000001000100000000000104000000000020000010000200000020000080000000100010000000400000000010008000008000000000040004000000040002000080000000000100000400000000600000000000000001000100000, 0x20000008000020000080000000024000000000020004000000010002000000002000000004000008000800000000008000000200400002000000080000000200000020000080000000010000000400002002000000100000800000, 0x200002000080000000400020000000400000000008000000200000010010000000020000000200004000002000040000000010000800000000040800000010000008000020000000000100000000400001000020000020000000800, 0x10002000000000100000000080080000000080000004008000010000000000800010000000000000002000000080100000000020000000084000000000008100000000200000001000080000000000400100000000200400000004000, 0x400000000020400000000000200002000200000000200000008000400000000004000000400040000001001000000002000100000000080001000000000010020000000001000020000020000000000402000010000000000200010000, 0x100000000002000080000000810000000001000040000100000000000400020000000001020000000000400000400400000000800000008000200000000002001000000008000400000200000000000400200004000000000040001000, 0x1000000000400002000020000001000000000004002000000004000200000000010000080080000000000200000100000000800400000020000400002000000000001000010004000000004000000000440000000040000200000000040, 0x40000000800000040001000000000042000000000040000000081000000000040080000000400000000040000020000040000100000010010000000000000000004000800010000000040000000000408000000400000010000000080, 0x8000008000000001002000008000000000100000000400020000100000200000001000001000040000000000008800000000080000001000000800000020000400004000000000080008000000000420000000000802000000000400],
  #[0x400000010000000200008000200000000400004000000002004000000100000400000000100000080000400001000000000000400000800000010004000080000040000000800000000200000000400000800008000004000008000, 0x8200000020000010000000400000040000020000080000008000004000000000400000080000040000000800000080000040000200000020000020000000002000000400000200000004000000400000200001000000100000100, 0x4000000100000004004000000000800800000000100010000000002000000080000004004000000200000100000004000000000800100000000020040000400000000100000000020002000000000480000000000090000000002000, 0x200000100000000002000040002000000000008000800020000000000080001000200000000008000100004000000000010001000080000000000200008000008000000000200004000100000000000400040001000000000008000200, 0x1000000004000200000001000800000008000200000001000000004000000002000000802000000000100020000080000000200040000000080000000100000080000004040000001000000000000400010000010000000080200000, 0x80000040000040000000020000040000000002100000000000400001000000100020000000200000000800000040000001010000020000000001000002000000008002000000200008000000000000400800020000000002000000008, 0x800000001008000000002000020001000000001000000080000000100400000000008000800000000080080000000400040000002000000002000000004040000000000800002000000800000000500000000200000000402000000, 0x10010000000800000200000004000000200000080000100000008000002000800000040000020000000200000010000004000010000000800000400000000020000002000000800000008000000400000100000400000020000010, 0x2000004000000008080000000100000000040400000000400000000801000000000200000000808000000008000000002020000000040000000080200000000040000000101000000001000000000404000000004000000010020000, 0x4000000020000000000800100000000080010000010000000800000800000000020000010000020004000000001000200000000008004000000000100000200000800100000000000042000000000000400080000000040008001000000, 0x2000000800000010000000000000000200004000008000000000100040000000008004000008000000000020000200000004200000001000000008000010000000010020000000010000800000000000400020000002008000000000020, 0x40000040000000400800000001000100000080000000000800080000000400000800100000002000000010000000800000002000000100000009000000004000000080000008000000020000000400008000800004000000400000, 0x10000000400000000010000010000008000000010000000802000002000000008000040000000010000020000000004001000080000000000400100000000080800000000040000000404000000000000401000000000100040000080000, 0x20000000000000000000000000000000000000000000000000000000000007ffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, 0x80000000004200000000000000020000000040010000010000000100000000001000002100000000002000002000000020008000010000000020000000002000004040000000004000004000000040002000002000000040000000004, 0x1000000000020000400001000010000000000008000100000800002000000000001000020000100000400002000000000008000020000200000800000000004000010000080001000008000000000004000010000080002000000000002, 0x800000000001040000002000004000000000004004000000100000080000000001200000000000400004000000020080000100000000100000000080000800800000000008000010000080000000080000002000001000008000040000, 0x1000000010000100000004000400000020000800000004000000002000000001000000401000000000080010000200000000100020000000040000000080000040000002020000000800000000001000040000040000000040100000, 0x100000001000008000004000000100000000080000002000008000200000000001400000000080000100000200000000001000008000000100010000000000000000400040040000000000040100000000020000000800020000800000, 0x20000000002002000000010000080000000002080000080000004000000000001000200000002001000000000200002000000200004000000000200080000000400000000810000000000400010000000000400000410000000000800, 0x802000000000080000100002000000000020000020001000000001000000001000800040000008000000000800000000800000800000808000000010000000000804000000020000000100008000008000000000100800000000000, 0x400000000040100000000000400004000400000000400000010000800000000001000000800010000000400400000004000200000000020002000000000020008000000000400040000040000000000804000020000000000400004000, 0x200008000000200008000000000802000000040000000200000000100000001000040000004000000020001000001000004000080000000400000000008200000002000008000000000020000010000000200004000004000010000, 0x40200000000001020000020000000010000000800000002000008000000001010000000400000008000000010000100000000000002000100000200000000008000001000000021000000040000100000000002000080000001000, 0x200000004000000040000000080200004000000000000800020000400000000001020000020000000000100004000000080000001008000000000020001000002000008000000000802000000001000000008000200008000000000040],
  #[0x10000040000001000000000800800000200000000080000004000020000000001000008000000804000000000005000000000080000800000008000020000400000000000200008000000010400000000400008000000000800000080, 0x2000000020000000020040000000008000080000000010000400000000080000001080000000000200080000000040400000000002000080000080000100000040000000100000001000000004000200040000040000000000020000400, 0x4000002000000000480000000000010040000200000000040000040000000001000010010000020000000000400000010040000000010000000400002000020000000020000000080400000000008001000000000200200000008000, 0x100000800000800000008001000001000000008000000000200000200000001002000000020000020004000000020000020000000001000000008000010000100000200000200000200000200000200000000000080000080000100, 0x10000000080000000000800200000000200000400100000000080020000000000001001000002000000000200800000000040000010000000080004001000000000002001000000400000001000080000000004010000000000008002000, 0x8000080000008000001000000100000010000001000000100000010000001800000080000010000001000000100000010000002000000200000040000004000000800000080000008000000800000080000008000001000000200, 0x80400000400000000400000000080004000001000008000000000400000001008000000001000000040100000800000000040000040000001000000040000200000010000100000000200000002000000101000004000000200000, 0x2000100000010000000000100001000002000000000402000000004000000001000080000800000001008000000010000000004000400000000100800000100000000400000000200002000800000000000804000000010000000008, 0x400010000000010000020000010000800000400000000000808000000000001000100008000000800000000080040000000000200000200000800008000000001000004000000040020000000100000200000400001000002000000, 0x20800000020000000800000040000001000000040000001000000040000001100000004000040000000008000000200001000000000400000010000100010000080000004000000000800004000000100000000040000200000010, 0x10000008000002000000200000400000100000008000000080000020000001000400000200000010000020000008000000400000008000002000000200080000020000002000004000001000000080000000800000400000020000, 0x8000000200000004010000000000040100000002000100000000010000000001040000000040000000800040000000004002000000000044000000004000000020010000000002000100000002000000001000010000000011000000, 0x8000000000400080000000002000002000008000020000000000410000000000001000001000008000200000000008000800080000000004010000000400000000800000000100800000000080000400010000000100000100000000020, 0x40000000100004000000080008000000000800000004020000000000800000001004000000000102000000000100000400000000440000001000000000400001000100000000000100000008020000000800000020000000100080000, 0x200000000000007ffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, 0x40000008000000000110000000200000004000000010000000810000000000200800000000020000000080000004080000001000000020000000400080000000008000000000020000001000000004080000004000000020000000004, 0x2000000400000000000100200000001002000000000004000002000020000040000000400004000000000400000008002000020000020000000000040000800000001000020040000000100000000040000080000200000800000000002, 0x8000001000000000180000000004000800000000200004000000000080000040000001000200000000020000100100000000010004000000100000020000000000840000000100000000800800000000008000080000000080040000, 0x40000080000000101000000002000040000100000000000200100000000800000200040000004000000020000001000000004000000200000012000000001000000100000002000000040000000800002001000008000000100000, 0x200000004000000001001000040000000200000000008000000a0000000200000008000000100000000800002000000010000800002000001000000000100400000000200000000200000020000100004000000002000000020800000, 0x10000002000000000000100040000400000010000200000000010000000800000008000008080000000000040000040008000002000000100000000800400000000000400080008000000200000001000000000802000000000200000800, 0x800000040000000000104000000080000400000000000400000100010000008000000040100000000000202000000000002040000000008000080000000010000800080000000000800000200040000000040000400000000100000000, 0x400000008000000100000000800000000200002000000001002000000080000200000000080000200001000000800000000001000002000000008002000040000100000000400000000100000001000000400004000010000004000, 0x4000000800000000120000000000020080000400000000080000080000000002000020020000040000000000800000020010000000004000000100004000008000000040000000100800000000002000400000000400400000010000, 0x80000010000000000100001000000081000000000040080000000400000004000001000000000108000008000000004000000020000000100400000000080080000000000200010000400000000200000001000000000100000001000],
  #[0x8000001000000000000100080000000040000100040000000040000800000010000100000002000000002000010000010000000000800040000000200000004800000000001000200000000004400000000020000008001000000000040, 0x800000020000000100800000100000002000800000008000000008000000010000004000008000080000800000040000000200000000040200000000400000100020000000000082000000000080000000220000000040000000080, 0x20004000000000100004001000000100000000001020000000001000020000000000800001000040000000081000000004000000010000004000800000000010000000800000024000000100000002000000100000008000000400, 0x200000000100000000100400010000000000002020000001000000000020000400080000000000400800000001000000004000080000000400010000200000100000000002000080000004000000020200000010000000000400008000, 0x80000010000000100002020000000200000010000000020000040000002000000080000000000010000000020000001000002040000002000000040000200000010000001000000000400004000000200000000100000008000100, 0x8000001000000100000100000400000040000020000000400000040000020010000001000001000004000000400000200000008000000800000000000000080000010000008000020000002000001000000020000004000002000, 0x1000000200000000102000000008000000020080000000800000000401000000400000000400000001000080000000200000000210000000008000000008000002008000000040000000081000000000800000000080200000000200, 0x4000000800000000000100020000000010000800000800100000004000000000004000002000800000020000200000000008000400000800000000021000000000040004000000001000040000000010010000000001000001000200000, 0x10000002000000000140000000000200000010001000040000000002000800000002000000040000400000400000000080000008080000000000080000002000400000004004000000000008000400008000000800000080000000008, 0x1000000200000000000100000200000800001000008000000100000004002000000040000000000200100000004000200000008000000000800001000000020004000000000110000000010000020000000004000000200000802000000, 0x200000040000000100000800010000008000000100002000001000004000000020000010000010000000000200000000800000400080000040000000200000200001000000004000080000200000100000000000800000010000010, 0x400000080000000000100010008000000000080004000010000000000100001000000800008000000000100000400020000000000000200010000000000040000020000400020000000000010000800040000000000040002000020000, 0x10000002000000100000080000100000008000002000004000000200000080000100000010000004000008000000400000100000400000020000010000020000002000000800001000000080000020000040000004000001000000, 0x100000000004000000100008002000004000000000400000200008000000000100000010000000802000000040000000100100000000000080002000100000010000000800000000400002000010000000000100040002000000000020, 0x2000020000000000108000000020000000004000080000008000000010100000004000000002000008000100000000040080000000001008000000008000002000000000402000008000000000008000100000010000000040400000, 0x100100000000000100000400040000000400000008000400000200000400000000000400004020000000000010000800000040001000004000000001000000004000008000000040008000008000000010008000010000000080000, 0x2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffe000000000000000000000000000000000, 0x4000000020020000000008004000000000800000020000010000000400400000020000000000000000200020000000004004000000000100100000008000000400000000120000000000002400000000080040000000010000000004, 0x4000000000004000800000800000080000080000000002004000000000100020000000080010000000000801000000000040000040000000800000800200000800000000000200040000000002000400080000000020008000000000002, 0x40000002004000000002000800000400000000040000400000002000000020800000008000000040000004000000010000400000000048000000000008000200000040000200000000002000040000000810000002000000040000, 0x20000100000400000000420000000000100000000800080010000000100000000010000040000100000000040000000820000010000000200000020000000080000400000010000000002000010000000400400004000000100000, 0x400002000000000000800001001000000001000000080002000000000020000200000100000008000000020010000800000040000008000000000040004000000004000100001000000000002010000000800000001000080000800000, 0x400000001000020000000800002000020000008000020000000800000000080000400000400020000008000000000002010000000000080010000000040200000004000004000000000002000004000008000010000040000000800, 0x1000001000000004000000200040001000000020000000020000000010040000010000000000800000040400000001000000800000400000000401000000000010100000000004000000002000080040000000000401000000000000, 0x100020000200000000004000010000000010000000500000000020000000400000004002000008000000000100000001001000000200000002000400000020000008000010000000000002000002000002000002000004000004000],
  #[0x800040000000008000000088000000008000000800000000802000000002000002000000000400000400002000200000002000000010000000010100000000002000010002000000000002800000000020000000010000000010000, 0x200400000002000000080002000000000040800000000000080080000000008000000800020000001000200000000080000080000000204000000040000040000080000000800000000002000008000004000080000002000001000, 0x8000000008010000000200000000800000002200000000800001000000000800008000100000000080004000000000400000000000004000000080000080010000000000400020000000002100000000200008000000001000000040, 0x8100000080000008000000200000100000010000040000020000002000000000200000200000020000000400000200000020000100000080000010000000001000001000000100000002000001000000100000800000400000080, 0x2000000040400000000100000000202000000004000000004008000000010000000002020000000010000000010100000000200000000400800000002000000000400000000002000000002020000000040000000080100000000400, 0x800001000000000001000010000004004000000000004000000200001001000000000008000080000400000100000000020000100000080000400000000100004000020000000000040000002002000010000004000000000008008000, 0x8000000800000000000400040000000100000080100000000100000400000008000080000001000000008000040000040000000000400020000000100000002400000000000800100000000003000000000010000004000800000000100, 0x1000000010000100000000000000000020010000040000001000000000080000100400000000001000004000000004002000000004002000010000000001000000040010000000000080000002200000000100000800000000100002000, 0x2000000080000000080020000000020000040000000008000200000000040000004040000000000100200000000021000000000008000040000040000080000100000000080000000800000002000100020000020000000000080000200, 0x100000000400000002000000100008000200000400000000002000100004000000100000000002000000082000000004000000010001000000000008000400000020002000000080000000002001000008000000000200008000200000, 0x10000000000080000040010000000000080000004000200010000000040000080000000040000100002000000008000400000000000200800000000200000020000100000002040000000000002008000100000000100000400000000008, 0x80008000040000040000000100000000008000400000000104000000000040000000404000000000100000800010000080000000002000004000000200001000000200000008000000002000020000001002000000200002000000, 0x10000000800000000280000000000400000020002000080000000004000200000004000000010000800000800000000100000002020000000000020000004000800000008008000000000002000800002000001000000020000000010, 0x40000000200008000000020010000000000200000001008000000000200000002001000000000204000000000200000800000000880000002000000000800002000040000000000200000002040000001000000040000000200020000, 0x80000200000000100001000000000010800000001000000008000000800000010000800000004001000000000008080000000001000008000008000800000008000001000000000400000002004000200000000008000000021000000, 0x10004000001000000400000001000000400000100000040000010000004000200000080000040000000080000020000008000004000001000000000000000008000004000001000000002000000800000200000100000040000020, 0x20000002000000010002000000400000002000000010000001000200000001000000001040000000002000001000000008200000040000000001000000010080000000800000000020000002080000000400000200000000010400000, 0x200000000010000200004000000000040004000080000000000400008000800000000020000800010000000000080008000100000000001000020002000000000000800020000400000000002000200004000000000040000800080000, 0x2000000000000000000000000003ffffff8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, 0x1000000020000001000400000000000a000000000800004000000040000000010000200000000140000000000040010000000800008000000002000000040004000000000400800000000100200000000010010000000008000000004, 0x8000000080000000001000100000000008004000400000000010001000000000100200000000000200020000000100000080040000000400000200000000008080000000002000008000000040004000002000000010010000000000002, 0x2000000002000000004000000800000008010000100000008000008000000000200000080100000000000100200000000200000100000001001000000000004008000000000100080004000000008000000000400000000004000040000, 0x4000002000000000000400080000000008000400000400080000002000000000002000001000400000010000100000000004001000002000000000080800000000100002000000000800020000000040040000000000800000800100000, 0x80000100000000400000800000000008400000004000000020000000400000008000400000002000800000000004200000000000800004000004002000000020000000800000001000000008002000100000000004000000080800000, 0x40001000000000000800002000000008800000002000000200000008000040000020000000100000001000000800020000200000000000400080000000002000040000000202000000008000100000000002000000204000000000800],
  #[0x1000000004000200000000008000000008020000080000002000000000100000040800000000000400008000000008004000000008000800004000000002000000080020000000000100000004080000000200001000000000200000000, 0x4000001000000000240000000000008100000800000000100000100000000004000008008000010000000001000000040020000000008000000200001000010000000010000000201000000000004000800000000100100000004000, 0x10000000000400020000000001000000008002000000004000400000800000800000000800010000000004004000000000001000080000002000000020080000000010040000000002000010001000000000000100400000000040010000, 0x2000000001080000001000000000008000800000200000000100200000000400000010000010000080000000080800000008000080000000040000000100000002010000000200000000010001000080000000000400800000001000, 0x1000200000100000000400000000008000080000080000080000000040200000000040000200008000000000200000008100000000010000000008040000001000000000000000040100000000400000000840000000040000000040, 0x400800000008000010000000000008000010000020000040000080000000800000000400001000000400004000008000000010040000000400000200000000800000400000004008000000010000020000000000080000020000080, 0x100000000080002000080000000000008000200008000000000400010000400000000100004000000000040002000080000000000400200008000000000080100000000001000040002000000000010000400000800000000008000400, 0x8000004000002000000400000008000004000000400001000000800000080040000020000004000000080000040000004000020000010000001000000000200000200000020000000400000200000020000080000080000008000, 0x800000400000004000000000100000008008000040000000800000000010001000000002000040020000000800001000000000001000000100000800010000000008000100010000000000800000020004000000040000400000000100, 0x100000040010000020000000000008001000000001000008010000000002000080000000000800400000020000000010000000204000000020000000400800000004000008000000000200000001000001000200000002000002000, 0x80020000000200000010000000008000040000100000000800400002000000100000040000000000800400000000400000400000000080000040020000000000400008000000080800000040000200000000100000010000000200, 0x800004000000080000000020000000c000000000010020000000002000010000400000000000001000000008000000000880000000000200000100000800000004000080000400000400000000800000000200002000000400200000, 0x400000010000000100008000000000008000020020000100000000000200008000008000080000000100000000020000020000200001000000000010000200040000000020000000020001000400000000008000020002000000000008, 0x200000000002001000000000000000008080000200000000000080001000100000000004001000002000000000010001000000020000040002000000000010000020001000004000000000080800000000080000001000020002000000, 0x20000008000000020000000080000008200000001000010000000000021000000000020002000000040000040000000800000004000000800100000000000000001100000000010000200000000008000040020000000001000000010, 0x200000100400000002000000000008000008010000000002000004000004000002000000080000000200010000400000010000000000040000400400000000000800000800000400040000000100000100008000008000000020000, 0x20000010000040000020000000009000000000008001000000020004000000004000000008000002001000000000002000000000100000800000100000000400000040000100000000020000000800004004000000200001000000, 0x40000800000080000200000000008000100000002040000004000000080000000000800004000000088000000100000002000000080000001000008000400000008000001000000004000000080001000000000040000100000020, 0x10000020000008000004000000008000002000000800000200000080000020001000000800000200000000400000100000040000020000008000004000200000080000040000000080000020000008000002000001000000400000, 0x800000008040000000040000000008040000000040000004020000000020000010000000020000000022000000002000000002010000000010000000020002000000004020000000002000000002010000000008000000010080000, 0x200000000000000000000000000000000000000000000001ffffffc0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, 0x8000400000000040000001000080000000008020000000000060000000002000000010008000000008000080000008000000000800080000000008800000000040000008004000000000040020000000400020000000004000000004, 0x10000000008000010000000000204000000000040000080000000040010004000000000004000400000800000000400100000000008040000000000010001000008000000000800200000000100000200010000000040004000000000002, 0x4002000000000400000000108000000000002008000000000040008000008000400000000004004000001000000000080000002000040000002000000100000001000000000004000040000080000000001000100000000040040000, 0x800004000400000000000000000800400000000004000000040200000000200100000000200010000000000020000100000000200200000000101000000000400000000200800000200000000020001000000010000000020100000],
  #[0x80010000080000080000000040000000010000800000000041000000000080000000801000000000200001000020000100000000000800008000000400002000000080000002000000004000040000000404000000400000800000, 0x4000000001000200000000000080008000000004000040000000048000000200000000800000001000200000020000010000000000480000000200000000010000008000020001000000800000002000000004008000000000400000800, 0x200200000001000000040001000000000100400000000000040040000000020000000400010000000800100000000200000200000000110000000100000100000040000000400000000008000004000002000200000001000000000, 0x100000100000000200001000000000080020000000010000000040001000040000002000080000000010000000200040000000000010000000000020004000800000000000100008000000800000008020000010000000000100004000, 0x40800000040000000000400020004000000002000000000040000400001000000100002000000080000000008000002000020004000000000400040000000000400002000000204000000200000008000000020000000800010000, 0x800000080000000000208000000100000800000000000800000040020000010000000080040000000000084000000000004010000000010000020000000020000200100000000001000000080010000000010000800000000200001000, 0x40000002000000020000800000000101000000000100000000044000000000100040000000000000000020000010000020000080000008008000000400000000002000400040000000020000000001004000001000000008000000040, 0x20020000100000004000000001000008000000200000000040000200000008800000020000001000000040000001000000040000002000000080000004080000004000020000000004000000100000800000000200000008000080, 0x8000020000010000002000000040000020000002000000040000020000002200000100000020000000400000200000020000000800000400000080000001000001000000100000002000001000000100000002000002000000400, 0x80000000400000000840000000400000004000000008000000042000000020000000040000000840000000200000000400000004000000042000000008000000080000001010000000080000000800000008000000080800000008000, 0x400000000008000008020000000010000000800080000000000040002000100000000008000000200002008000000080000000800000000400004000000000000800002000000000080100000008000000000100080008000000000100, 0x2000000002020000002000000000010000200000400000000040400000000800000020000020000100000000101000000002000020000000080000000040000004020000000080000000020000400100000000000101000000002000, 0x10000000010008000000200000002000100000040000000000040000800004000080000000002000000100002000000000a00000000400000100000002000000100080000000000040010000000002080000000001002000000000200, 0x400000800002000000004010000000002000100000000000040000101000000010000000040002000000000004000010008000000100000000040000200000000800000400000800008000004000000020040000000100000200000, 0x2000001000000004000000008000000400001000010000000000040080000000010001000010000000000040000080000008080000002000000010000020000000020008000000020001000000000000800040000004010000000000008, 0x20000000200000000400400002000000010000000000400000050000000800000020000000080000000400008000000040000400001000000800000000080200000000100000000100000010000080002000000008000000082000000, 0x1000000080000002000020020000000080000004000000000040800000000400000001000000100400000004000002000040000000001004000000010000400000000010000000400001000100000000000202000000010000000010, 0x8000000000040000080010000000800000000400001000000000040000082000000004000000000400001002000000000001000100008000000000802000000010000000200000000020400000000010000080000000400040000020000, 0x200000000001000800000010000000020040000800000000000040004000080000000002004000008000000000040000800000010000020001000000000008000010000800002000000000200400000000200000000800080001000000, 0x100000100000100000100000200000200000200000000000040000040000040000400000800000004000800000800000004000000000200000200000002004000000040000040008000000040000040000000000000000010000020, 0x1000000040000000004000080000004002000000000001000000040100000400000008000000008000020000000800400000000001000000080040000200000020000000004000010000000401000000000000800000040020000400000, 0x10000004000001000000800000200000080000020000000040000010000004000200000100000040000010000004000001000000004000001000000800040000010000008000002000000800000200000000400000200000080000, 0x20000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003ffffff, 0x10001000000400000020000080000020000001000000010000004000000200080000020000002000004000001000000080000001000000400000040000000002000001000000080000100000040000002000000040000010000001, 0xa000000200000020000004000000400000040000004000000400000040000004000000800000080000008000000800000080000010000001000000200000020000004000000400000040000004000000400000080000008000001],
  #[0x200000000800080000000000400010000200000000004000100002000000000008001000100000000000800020000400000000008000400008000000000040000040000000000000020000800010000000000200008000200000000001, 0x800000000100100000000000200000080000400400000100000000000100000800020000000008000040000002000010000000002000001000008000080000000000400800004000001000000000001001000000080000800000000001, 0x4000000000010002000002000000040000040000000001002000000000080010000000040008000000000400800000000020000020000002000002000000000400000000000100020000000008001000200000000010004000000000001, 0x2000800000001000000004020000000008000000010080000000100000000040040000000100000000201000000000400000000808000000010000000008008000000020000000040200000000080000000100800000002000000001, 0x4000000040040000000010001000000000200000008000020000000800800000008000000400000000080040000000008008000000000200200000010000000800000000240000000000004800000000100010000000004000000001, 0x20000020000000100000001000000800100000000800000080000000400080000000080000000820000002000000000080000000400000410000000000800000000820000000200000020000000000820000002000000020000000001, 0x80000000008400000000008000008000000080020000020000000040000000002000004040000000004000004000000040002000004000000040000000004000001080000000008000008000000010004000004000000080000000001, 0x8000100000000080000002000100000000010008000000000088000000004000000020010000000002000100000002000000001000020000000011000000000080000002008000000000010040000000800040000000008000000001, 0x100008000000040000040010000000080000080000000002000000010000010000100000200000200000200000200000200000000000080000080000100000200000400000002000400000400000002000000000100000100000001, 0x200000004000010000000080001000004000002000040000000800000400000400000001000008000000000020000010000000000008000004000020000000100000100000080008000000020000010000000000400000200000001, 0x1000000001004000000000000000040800000000400000004010000000008000002000000002040000000000400000001004000000080000000040200000080000000080000000202000000008000000004001000000001000000001, 0x40000010000000000204000000400000001000000020000000220000000000400200000000040000000100000008100000000400000040000000100100000000010002000000040000000400000008100000008000000040000000001, 0x400080000020000040000000000100000040000000400800000001000002000000001000004000000040010000000100000200000800001000002000000002000000040000010000100000200000080000000000200000400000001, 0x10000000400000004008000000000014000000000200001000000080000000020000400000000210000000000010020000001000010000000000800000080001000000000801000000000200080000000020020000000010000000001, 0x800002000000002010000000002000000002010000000200000000201000000000000804000000008000000100800000000800000000100800000001000800000001000000001000800000000800000000800400000000800000001, 0x1000000000080000200000800008000000000020000080000400001000000000004000010000080001000008000000000004000010000100002000000000002000008000200000800004000000000002000040000200001000000000001, 0x20400000010000080000000020000000800004000000000800000020000100010000080000004000000000800004000000100000000040000200000010200000008000000400000010000000400000010000000800000020000001, 0x10000000004000008000000000802000000000100000040000000100008002000000000002000000000400000001000080000000004020000000000008004000020000000000400100000000080000100040000000020010000000000001, 0x40000200000800000080000000400000008000000810000000200004000000000008000001000000020400000040000100000000004000080000002000100000004000010000000001000004000000080000000000000040000001, 0x100001000000000008000200000800000000004000100008000000000040001000000000400020000800000000040001000040000000000800020000800000000400010000000000100040001000000000008000002000100000000001, 0x8000000040000000000800400000000020002000200000000008004000000000080800000000000100010000000080000200020000000200000100000000020040000000008000004000000020002000008000000040008000000000001, 0x80000020000001000000100200002000000100000000040000002000020000000800000010000100000000200000002000000202000004000000400000010000100000002000000004000000200000400000001000000080000001, 0x2000000200000000000400100000004001000000000002000001000010000100000000200002000000001000000004008000010000080000000000020000400000004000010020000000080000000020000200000100002000000000001, 0x400000000002000020001000000000200010000800000000000400020000200000100000000000400020000080000000000800040040000000000400008000004000040000000000800002000100000000001000004000400000000001, 0x4000000800000100000040000008000001000000200000040000008000001000000200000080000010000002000000400000100000020000004000001000000200000080000010000002000000400000080000020000004000001]
]

def unpack : Nat → Nat → List Nat
  | 0, _ => []
  | n+1, b => (b % 1024) :: unpack n (b / 1024)

def row (r : Nat) : List Nat :=
  let (n, b) := ((packedRows.getD (r/25) #[]).getD (r%25) (0,0))
  unpack n b

def col (c : Nat) : Nat :=
  (packedCols.getD (c/25) #[]).getD (c%25) 0

end Fig27Certificate


end

section
/- Component SurvivorCore.lean -/
namespace Fig27Certificate
open scoped BigOperators

def checkedUnion (f : Nat → Nat) : List Nat → Option Nat
  | [] => some 0
  | x::xs => match checkedUnion f xs with
    | none => none
    | some s => if (f x &&& s) = 0 then some (f x ||| s) else none

theorem checkedUnion_sound (f : Nat → Nat) (xs : List Nat) (s : Nat)
    (ok : checkedUnion f xs = some s) :
    (∀ k, s.testBit k = true ↔ ∃ x ∈ xs, (f x).testBit k = true) ∧
      (∀ x ∈ xs, ∀ y ∈ xs, x ≠ y → ∀ k,
        ¬ ((f x).testBit k = true ∧ (f y).testBit k = true)) := by
  induction xs generalizing s with
  | nil =>
    have e : s=0 := by simpa [checkedUnion,eq_comm] using ok
    subst s
    simp
  | cons a tail ih =>
    cases ht : checkedUnion f tail with
    | none => simp [checkedUnion,ht] at ok
    | some b =>
      by_cases hd : (f a &&& b)=0
      · have he : f a ||| b = s := by simpa [checkedUnion,ht,hd] using ok
        subst s
        obtain ⟨hmem,hdis⟩ := ih b ht
        have noBoth (v : Nat) (hv : v∈tail) (k : Nat) :
           ¬ ((f a).testBit k = true ∧ (f v).testBit k = true) := by
          rintro ⟨ha,hv'⟩
          have hb := (hmem k).mpr ⟨v,hv,hv'⟩
          have E := congrArg (fun w : Nat => w.testBit k) hd
          simp [Nat.testBit_land,ha,hb] at E
        constructor
        · intro k
          simp only [Nat.testBit_lor, Bool.or_eq_true, hmem k, List.mem_cons]
          constructor
          · rintro (ha | ⟨x,hx,h⟩)
            · exact ⟨a,Or.inl rfl,ha⟩
            · exact ⟨x,Or.inr hx,h⟩
          · rintro ⟨x,hx,hbit⟩
            rcases hx with e | t
            · exact Or.inl (e ▸ hbit)
            · exact Or.inr ⟨x,t,hbit⟩
        · intro x hx y hy hxy k
          rcases List.mem_cons.mp hx with hx | hx
          · subst x
            rcases List.mem_cons.mp hy with hy | hy
            · exact (hxy hy.symm).elim
            · exact noBoth y hy k
          · rcases List.mem_cons.mp hy with hy | hy
            · subst y
              exact fun h => noBoth x hx k ⟨h.2,h.1⟩
            · exact hdis x hx y hy hxy k
      · simp [checkedUnion,ht,hd] at ok

def rowCheck (n : Nat) (rows : Nat → List Nat) (cols : Nat → Nat) (r : Nat) : Bool :=
  decide (rows r).Nodup &&
    ((rows r).all (fun c => decide (c<n) && (cols c).testBit r) &&
      (checkedUnion (fun c => cols c ^^^ (2^r)) (rows r)).isSome)

theorem rowCheck_sound {n : Nat} {rows : Nat → List Nat} {cols : Nat → Nat} {r : Nat}
    (h : rowCheck n rows cols r = true) :
    (rows r).Nodup ∧ (∀ c ∈ rows r, c<n ∧ (cols c).testBit r = true) ∧
      (∀ a ∈ rows r, ∀ b ∈ rows r, a ≠ b → ∀ k,
        ¬ ((cols a ^^^ (2^r)).testBit k = true ∧ (cols b ^^^ (2^r)).testBit k = true)) := by
  simp only [rowCheck, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨hn,hall,hmask⟩ := h
  refine ⟨hn,?_,?_⟩
  · intro c hc
    have H := List.all_eq_true.mp hall c hc
    simpa only [Bool.and_eq_true, decide_eq_true_eq] using H
  · let f := fun c => cols c ^^^ (2^r)
    cases hs : checkedUnion f (rows r) with
    | none => change (checkedUnion f (rows r)).isSome = true at hmask; simp [hs] at hmask
    | some b => exact (checkedUnion_sound f (rows r) b hs).2

def rowSet {n : Nat} (rows : Nat → List Nat) (r : Fin n) : Finset (Fin n) :=
  Finset.univ.filter (fun c => c.val∈rows r.val)

def pairEmbed {n : Nat} (r : Fin n) : Fin n ↪ Fin n × Fin n :=
  ⟨fun c => (r,c),fun _ _ h => congrArg Prod.snd h⟩

def support {n : Nat} (rows : Nat → List Nat) : Finset (Fin n × Fin n) :=
  Finset.univ.biUnion (fun r => (rowSet rows r).map (pairEmbed r))

@[simp] theorem mem_support {n : Nat} {rows : Nat → List Nat} {r c : Fin n} :
    (r,c)∈support rows ↔ c.val∈rows r.val := by
  simp only [support, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_map,
    rowSet, Finset.mem_filter]
  constructor
  · rintro ⟨a,b,hb,he⟩
    change (a,b)=(r,c) at he
    cases he
    exact hb
  · intro hc
    exact ⟨r,c,hc,rfl⟩

theorem rectFree_of_rows {n : Nat} (rows : Nat → List Nat) (cols : Nat → Nat)
    (chk : ∀ r<n, rowCheck n rows cols r = true) :
    OMA.S_oeis_a352801.RectFree (support (n:=n) rows) := by
  intro r s c d hrs hcd
  simp only [mem_support]
  rintro ⟨hrc,hrd,hsc,hsd⟩
  obtain ⟨_,_,hDis⟩ := rowCheck_sound (chk r.val r.isLt)
  obtain ⟨_,hCol,_⟩ := rowCheck_sound (chk s.val s.isLt)
  have hrs' : r.val ≠ s.val := fun H => hrs (Fin.ext H)
  have hcd' : c.val ≠ d.val := fun H => hcd (Fin.ext H)
  apply hDis c.val hrc d.val hrd hcd' s.val
  simp only [Nat.testBit_xor, Nat.testBit_two_pow_of_ne hrs', Bool.bne_false]
  exact ⟨(hCol c.val hsc).2,(hCol d.val hsd).2⟩

theorem rowSet_card {n : Nat} {rows : Nat → List Nat} {cols : Nat → Nat}
    (chk : ∀ r<n, rowCheck n rows cols r = true) (r : Fin n) :
    (rowSet rows r).card = (rows r.val).length := by
  obtain ⟨hn,hr,_⟩ := rowCheck_sound (chk r.val r.isLt)
  let emb : Fin n ↪ Nat := ⟨Fin.val, Fin.val_injective⟩
  have E : (rowSet rows r).map emb = (rows r.val).toFinset := by
    ext c
    simp only [rowSet, Finset.mem_map, Finset.mem_filter, Finset.mem_univ,true_and,List.mem_toFinset]
    constructor
    · rintro ⟨j,hj,e⟩
      change j.val = c at e
      exact e ▸ hj
    · intro h
      exact ⟨⟨c,(hr c h).1⟩,h,rfl⟩
  rw [←Finset.card_map emb, E, List.toFinset_card_of_nodup hn]

theorem support_card {n : Nat} {rows : Nat → List Nat} {cols : Nat → Nat}
    (chk : ∀ r<n, rowCheck n rows cols r = true) :
    (support (n:=n) rows).card = ∑ r : Fin n, (rows r.val).length := by
  unfold support
  have H : (↑(Finset.univ : Finset (Fin n)) : Set (Fin n)).PairwiseDisjoint
      (fun r => (rowSet rows r).map (pairEmbed r)) := by
    intro a _ b _ hab
    apply Finset.disjoint_left.mpr
    intro x hx hy
    obtain ⟨u,_,hu⟩ := Finset.mem_map.mp hx
    obtain ⟨v,_,hv⟩ := Finset.mem_map.mp hy
    exact hab (congrArg Prod.fst (hu.trans hv.symm))
  rw [Finset.card_biUnion H]
  simp_rw [Finset.card_map, rowSet_card chk]


end Fig27Certificate


end

section
/- Component CheckedWitness.lean -/
open scoped BigOperators
namespace Fig27Certificate
set_option maxRecDepth 500000 in
set_option maxHeartbeats 200000000 in
theorem checkChunk00 : ((List.range' 0 25).all (rowCheck 750 row col)) = true := by
  decide +kernel

set_option maxRecDepth 500000 in
set_option maxHeartbeats 200000000 in
theorem checkChunk01 : ((List.range' 25 25).all (rowCheck 750 row col)) = true := by
  decide +kernel

set_option maxRecDepth 500000 in
set_option maxHeartbeats 200000000 in
theorem checkChunk02 : ((List.range' 50 25).all (rowCheck 750 row col)) = true := by
  decide +kernel

set_option maxRecDepth 500000 in
set_option maxHeartbeats 200000000 in
theorem checkChunk03 : ((List.range' 75 25).all (rowCheck 750 row col)) = true := by
  decide +kernel

set_option maxRecDepth 500000 in
set_option maxHeartbeats 200000000 in
theorem checkChunk04 : ((List.range' 100 25).all (rowCheck 750 row col)) = true := by
  decide +kernel

set_option maxRecDepth 500000 in
set_option maxHeartbeats 200000000 in
theorem checkChunk05 : ((List.range' 125 25).all (rowCheck 750 row col)) = true := by
  decide +kernel

set_option maxRecDepth 500000 in
set_option maxHeartbeats 200000000 in
theorem checkChunk06 : ((List.range' 150 25).all (rowCheck 750 row col)) = true := by
  decide +kernel

set_option maxRecDepth 500000 in
set_option maxHeartbeats 200000000 in
theorem checkChunk07 : ((List.range' 175 25).all (rowCheck 750 row col)) = true := by
  decide +kernel

set_option maxRecDepth 500000 in
set_option maxHeartbeats 200000000 in
theorem checkChunk08 : ((List.range' 200 25).all (rowCheck 750 row col)) = true := by
  decide +kernel

set_option maxRecDepth 500000 in
set_option maxHeartbeats 200000000 in
theorem checkChunk09 : ((List.range' 225 25).all (rowCheck 750 row col)) = true := by
  decide +kernel

set_option maxRecDepth 500000 in
set_option maxHeartbeats 200000000 in
theorem checkChunk10 : ((List.range' 250 25).all (rowCheck 750 row col)) = true := by
  decide +kernel

set_option maxRecDepth 500000 in
set_option maxHeartbeats 200000000 in
theorem checkChunk11 : ((List.range' 275 25).all (rowCheck 750 row col)) = true := by
  decide +kernel

set_option maxRecDepth 500000 in
set_option maxHeartbeats 200000000 in
theorem checkChunk12 : ((List.range' 300 25).all (rowCheck 750 row col)) = true := by
  decide +kernel

set_option maxRecDepth 500000 in
set_option maxHeartbeats 200000000 in
theorem checkChunk13 : ((List.range' 325 25).all (rowCheck 750 row col)) = true := by
  decide +kernel

set_option maxRecDepth 500000 in
set_option maxHeartbeats 200000000 in
theorem checkChunk14 : ((List.range' 350 25).all (rowCheck 750 row col)) = true := by
  decide +kernel

set_option maxRecDepth 500000 in
set_option maxHeartbeats 200000000 in
theorem checkChunk15 : ((List.range' 375 25).all (rowCheck 750 row col)) = true := by
  decide +kernel

set_option maxRecDepth 500000 in
set_option maxHeartbeats 200000000 in
theorem checkChunk16 : ((List.range' 400 25).all (rowCheck 750 row col)) = true := by
  decide +kernel

set_option maxRecDepth 500000 in
set_option maxHeartbeats 200000000 in
theorem checkChunk17 : ((List.range' 425 25).all (rowCheck 750 row col)) = true := by
  decide +kernel

set_option maxRecDepth 500000 in
set_option maxHeartbeats 200000000 in
theorem checkChunk18 : ((List.range' 450 25).all (rowCheck 750 row col)) = true := by
  decide +kernel

set_option maxRecDepth 500000 in
set_option maxHeartbeats 200000000 in
theorem checkChunk19 : ((List.range' 475 25).all (rowCheck 750 row col)) = true := by
  decide +kernel

set_option maxRecDepth 500000 in
set_option maxHeartbeats 200000000 in
theorem checkChunk20 : ((List.range' 500 25).all (rowCheck 750 row col)) = true := by
  decide +kernel

set_option maxRecDepth 500000 in
set_option maxHeartbeats 200000000 in
theorem checkChunk21 : ((List.range' 525 25).all (rowCheck 750 row col)) = true := by
  decide +kernel

set_option maxRecDepth 500000 in
set_option maxHeartbeats 200000000 in
theorem checkChunk22 : ((List.range' 550 25).all (rowCheck 750 row col)) = true := by
  decide +kernel

set_option maxRecDepth 500000 in
set_option maxHeartbeats 200000000 in
theorem checkChunk23 : ((List.range' 575 25).all (rowCheck 750 row col)) = true := by
  decide +kernel

set_option maxRecDepth 500000 in
set_option maxHeartbeats 200000000 in
theorem checkChunk24 : ((List.range' 600 25).all (rowCheck 750 row col)) = true := by
  decide +kernel

set_option maxRecDepth 500000 in
set_option maxHeartbeats 200000000 in
theorem checkChunk25 : ((List.range' 625 25).all (rowCheck 750 row col)) = true := by
  decide +kernel

set_option maxRecDepth 500000 in
set_option maxHeartbeats 200000000 in
theorem checkChunk26 : ((List.range' 650 25).all (rowCheck 750 row col)) = true := by
  decide +kernel

set_option maxRecDepth 500000 in
set_option maxHeartbeats 200000000 in
theorem checkChunk27 : ((List.range' 675 25).all (rowCheck 750 row col)) = true := by
  decide +kernel

set_option maxRecDepth 500000 in
set_option maxHeartbeats 200000000 in
theorem checkChunk28 : ((List.range' 700 25).all (rowCheck 750 row col)) = true := by
  decide +kernel

set_option maxRecDepth 500000 in
set_option maxHeartbeats 200000000 in
theorem checkChunk29 : ((List.range' 725 25).all (rowCheck 750 row col)) = true := by
  decide +kernel

theorem allChunks (k : Nat) (hk : k<30) :
    ((List.range' (25*k) 25).all (rowCheck 750 row col)) = true := by
  interval_cases k
  · exact checkChunk00
  · exact checkChunk01
  · exact checkChunk02
  · exact checkChunk03
  · exact checkChunk04
  · exact checkChunk05
  · exact checkChunk06
  · exact checkChunk07
  · exact checkChunk08
  · exact checkChunk09
  · exact checkChunk10
  · exact checkChunk11
  · exact checkChunk12
  · exact checkChunk13
  · exact checkChunk14
  · exact checkChunk15
  · exact checkChunk16
  · exact checkChunk17
  · exact checkChunk18
  · exact checkChunk19
  · exact checkChunk20
  · exact checkChunk21
  · exact checkChunk22
  · exact checkChunk23
  · exact checkChunk24
  · exact checkChunk25
  · exact checkChunk26
  · exact checkChunk27
  · exact checkChunk28
  · exact checkChunk29

theorem checks (r : Nat) (hr : r<750) : rowCheck 750 row col r = true := by
  have H := List.all_eq_true.mp (allChunks (r/25) (by omega))
  exact H r (List.mem_range'_1.mpr (by omega))

set_option maxRecDepth 500000 in
set_option maxHeartbeats 200000000 in
theorem sizeSum : (∑ r : Fin 750, (row r.val).length) = 20825 := by
  decide +kernel

theorem explicit750 :
    ∃ S : Finset (Fin 750 × Fin 750), OMA.S_oeis_a352801.RectFree S ∧ S.card = 20825 :=
  ⟨support row, rectFree_of_rows row col checks, (support_card checks).trans sizeSum⟩

end Fig27Certificate


end

section
/- Component Main27.lean -/
open OMA.S_oeis_a352801

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a352801.main) := by
  obtain ⟨S, hS, hCard⟩ := Fig27Certificate.explicit750
  exact A352801Disproof.refute_of_separation 750 20825 (by decide) S hS hCard
    A352801Small.symm_strict750

end

