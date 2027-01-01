import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Sets
import Mathlib.Tactic.Push
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.Tauto

/-!
Two-point labeled compression after adding a row close to a baseline.

The message is an unordered pair. The proofs may choose an orientation
internally, but the decoder only receives a finset of two labeled points.
-/

namespace PairCompression

noncomputable section
open scoped Classical
variable {X : Type}

def VC2 (H : Set (X → Bool)) : Prop :=
  ∀ D : Finset X, (∀ f : X → Bool, ∃ h ∈ H, ∀ x ∈ D, h x = f x) → D.card ≤ 2

def aug (H : Set (X → Bool)) (a : X → Bool) : Set (X → Bool) :=
  {g | g ∈ H ∨ g = a ∨ ∃ x, g = fun y => if y = x then !a y else a y}

def pos (a h : X → Bool) (i : X) : Prop := h i ≠ a i

lemma pos_eq {a h l : X → Bool} {i : X}
    (h₁ : pos a h i) (h₂ : pos a l i) : h i = l i := by
  unfold pos at *
  revert h₁ h₂
  cases h i <;> cases l i <;> cases a i <;> decide

lemma neg_eq {a h : X → Bool} {i : X} (u : ¬ pos a h i) : h i = a i :=
  not_ne_iff.mp u

lemma pos_flip {a h : X → Bool} {i : X} (u : pos a h i) : (!a i) = h i := by
  unfold pos at u
  revert u
  cases h i <;> cases a i <;> decide

variable {a : X → Bool} {H : Set (X → Bool)} {i j k : X}

def forced (a : X → Bool) (H : Set (X → Bool)) (i j k : X) : Prop :=
  ∀ h ∈ H, pos a h i → pos a h j → pos a h k

lemma force_three (good : VC2 (aug H a))
    (e : ∃ h ∈ H, pos a h i ∧ pos a h j ∧ pos a h k) :
    forced a H i j k ∨ forced a H j k i ∨ forced a H i k j := by
  obtain ⟨h, hh, hi, hj, hk⟩ := e
  by_contra! bad
  rcases bad with ⟨a₃,a₁,a₂⟩
  unfold forced at a₁ a₂ a₃
  push Not at a₁ a₂ a₃
  obtain ⟨p, hp, pj, pk, pi⟩ := a₁
  obtain ⟨q, hq, qi, qk, qj⟩ := a₂
  obtain ⟨r, hr, ri, rj, rk⟩ := a₃
  have ij : i ≠ j := fun he => pi (he.symm ▸ pj)
  have ik : i ≠ k := fun he => pi (he.symm ▸ pk)
  have jk : j ≠ k := fun he => qj (he.symm ▸ qk)
  have hcard : ({i,j,k} : Finset X).card ≤ 2 := by
    apply good
    intro f
    simp only [Finset.forall_mem_insert, Finset.mem_singleton, forall_eq]
    by_cases fi : pos a f i
    · by_cases fj : pos a f j
      · by_cases fk : pos a f k
        · exact ⟨h, Or.inl hh, pos_eq hi fi, pos_eq hj fj, pos_eq hk fk⟩
        · exact ⟨r, Or.inl hr, pos_eq ri fi, pos_eq rj fj, (neg_eq rk).trans (neg_eq fk).symm⟩
      · by_cases fk : pos a f k
        · exact ⟨q, Or.inl hq, pos_eq qi fi, (neg_eq qj).trans (neg_eq fj).symm, pos_eq qk fk⟩
        · refine ⟨fun y => if y = i then !a y else a y, Or.inr (Or.inr ⟨i,rfl⟩), ?_⟩
          simp [Ne.symm ij, Ne.symm ik, pos_flip fi, neg_eq fj, neg_eq fk]
    · by_cases fj : pos a f j
      · by_cases fk : pos a f k
        · exact ⟨p, Or.inl hp, (neg_eq pi).trans (neg_eq fi).symm, pos_eq pj fj, pos_eq pk fk⟩
        · refine ⟨fun y => if y = j then !a y else a y, Or.inr (Or.inr ⟨j,rfl⟩), ?_⟩
          simp [ij, Ne.symm jk, neg_eq fi, pos_flip fj, neg_eq fk]
      · by_cases fk : pos a f k
        · refine ⟨fun y => if y = k then !a y else a y, Or.inr (Or.inr ⟨k,rfl⟩), ?_⟩
          simp [ik, jk, neg_eq fi, neg_eq fj, pos_flip fk]
        · exact ⟨a, Or.inr (Or.inl rfl), (neg_eq fi).symm, (neg_eq fj).symm, (neg_eq fk).symm⟩
  simp [ij,ik,jk] at hcard

end
end PairCompression

namespace PairCompression
noncomputable section
open scoped Classical
variable {X : Type} [Finite X]

def cell (a : X → Bool) (H : Set (X → Bool)) (i j : X) : Finset (X → Bool) :=
  letI := Fintype.ofFinite X
  Finset.univ.filter (fun h => h ∈ H ∧ pos a h i ∧ pos a h j)

variable {a : X → Bool} {H : Set (X → Bool)} {P : Finset X} {i j k : X}

@[simp] lemma cell_iff {h : X → Bool} :
    h ∈ cell a H i j ↔ h ∈ H ∧ pos a h i ∧ pos a h j := by
  simp [cell]

lemma pair_min (a : X → Bool) (H : Set (X → Bool)) (large : 2 ≤ P.card) :
    ∃ i ∈ P, ∃ j ∈ P, i ≠ j ∧
      ∀ x ∈ P, ∀ y ∈ P, x ≠ y → (cell a H i j).card ≤ (cell a H x y).card := by
  obtain ⟨u,hu,v,hv,huv⟩ := Finset.one_lt_card.mp large
  let R := (P ×ˢ P).filter (fun t => t.1 ≠ t.2)
  have hR : R.Nonempty := ⟨(u,v), by simp [R,hu,hv,huv]⟩
  obtain ⟨⟨i,j⟩, hij, hmin⟩ := Finset.exists_min_image R
    (fun t => (cell a H t.1 t.2).card) hR
  obtain ⟨⟨hi,hj⟩,hne⟩ := (show (i ∈ P ∧ j ∈ P) ∧ i ≠ j from by simpa [R] using hij)
  exact ⟨i,hi,j,hj,hne,fun x hx y hy hxy => hmin (x,y) (by simp [R,hx,hy,hxy])⟩

/-- Once an old row in a minimum cell is positive at k, every row there is positive at k. -/
lemma min_cell_forced (good : VC2 (aug H a))
    (hi : i ∈ P) (hj : j ∈ P) (hk : k ∈ P)
    (mn : ∀ x ∈ P, ∀ y ∈ P, x ≠ y → (cell a H i j).card ≤ (cell a H x y).card)
    (hit : ∃ h ∈ cell a H i j, pos a h k) : forced a H i j k := by
  obtain ⟨h,hh,hk'⟩ := hit
  obtain ⟨hH,h₁,h₂⟩ := cell_iff.mp hh
  rcases force_three good ⟨h,hH,h₁,h₂,hk'⟩ with f | f | f
  · exact f
  · intro u hu ui uj
    by_contra uk
    have lt : cell a H j k ⊂ cell a H i j := by
      refine Finset.ssubset_def.mpr ⟨?_,?_⟩
      · intro v hv
        obtain ⟨vH,vj,vk⟩ := cell_iff.mp hv
        exact cell_iff.mpr ⟨vH,f v vH vj vk,vj⟩
      · exact fun sub => uk (cell_iff.mp (sub (cell_iff.mpr ⟨hu,ui,uj⟩))).2.2
    exact (Nat.not_lt_of_le (mn j hj k hk (fun e => uk (e ▸ uj)))) (Finset.card_lt_card lt)
  · intro u hu ui uj
    by_contra uk
    have lt : cell a H i k ⊂ cell a H i j := by
      refine Finset.ssubset_def.mpr ⟨?_,?_⟩
      · intro v hv
        obtain ⟨vH,vi,vk⟩ := cell_iff.mp hv
        exact cell_iff.mpr ⟨vH,vi,f v vH vi vk⟩
      · exact fun sub => uk (cell_iff.mp (sub (cell_iff.mpr ⟨hu,ui,uj⟩))).2.2
    exact (Nat.not_lt_of_le (mn i hi k hk (fun e => uk (e ▸ ui)))) (Finset.card_lt_card lt)

lemma constant_on_min_pair (good : VC2 (aug H a)) (large : 2 ≤ P.card) :
    ∃ i ∈ P, ∃ j ∈ P, i ≠ j ∧
      ∀ x ∈ P, ∀ u ∈ cell a H i j, ∀ v ∈ cell a H i j, u x = v x := by
  obtain ⟨i,hi,j,hj,hij,mn⟩ := pair_min a H large
  refine ⟨i,hi,j,hj,hij,?_⟩
  intro x hx u hu v hv
  by_cases e : ∃ h ∈ cell a H i j, pos a h x
  · have f := min_cell_forced good hi hj hx mn e
    obtain ⟨a₁,b₁,c₁⟩ := cell_iff.mp hu
    obtain ⟨a₂,b₂,c₂⟩ := cell_iff.mp hv
    exact pos_eq (f u a₁ b₁ c₁) (f v a₂ b₂ c₂)
  · exact (neg_eq (fun h' => e ⟨u,hu,h'⟩)).trans
      (neg_eq (fun h' => e ⟨v,hv,h'⟩)).symm

end
end PairCompression

namespace PairCompression
noncomputable section
open scoped Classical
variable {X : Type}

abbrev Rule (X : Type) := X → X → X → Prop
def Fits (h : X → Bool) (S : Finset (X × Bool)) : Prop :=
  ∀ x b, (x,b) ∈ S → h x = b

def Pairs (K : Set (X → Bool)) : Prop :=
  ∃ g : Finset (X × Bool) → X → Bool, ∀ S : Finset (X × Bool),
    (∃ h ∈ K, Fits h S) → 2 ≤ S.card → ∃ T ∈ S.powersetCard 2, Fits (g T) S

def Agrees (P N : Finset X) (r : X → Prop) : Prop :=
  (∀ x ∈ P, r x) ∧ (∀ x ∈ N, ¬ r x)

def Hit (pp pm : Rule X) (P N : Finset X) : Prop :=
  (∃ i ∈ P, ∃ j ∈ P, i ≠ j ∧ Agrees P N (pp i j)) ∨
  (∃ i ∈ P, ∃ j ∈ N, Agrees P N (pm i j)) ∨ P = ∅

def decode (a : X → Bool) (pp pm : Rule X) (T : Finset (X × Bool)) (x : X) :=
  if (∃ i j, (i,!a i) ∈ T ∧ (j,!a j) ∈ T ∧ i ≠ j ∧ pp i j x) ∨
     (∃ i j, (i,!a i) ∈ T ∧ (j,a j) ∈ T ∧ pm i j x)
  then !a x else a x

variable {a h : X → Bool} {P N : Finset X} {pp pm : Rule X} {i j x : X}

lemma at_pp (sym : ∀ i j x, pp i j x → pp j i x) (ne : i ≠ j) :
    decode a pp pm {(i,!a i),(j,!a j)} x = if pp i j x then !a x else a x := by
  have m : ∀ u : X, (u,!a u) ∈ ({(i,!a i),(j,!a j)} : Finset (X × Bool)) ↔ u = i ∨ u = j := by
    intro u
    simp [Prod.mk.injEq]
    grind
  have n : ∀ u : X, (u,a u) ∉ ({(i,!a i),(j,!a j)} : Finset (X × Bool)) := by
    intro u
    simp [Prod.mk.injEq]
    grind
  unfold decode
  simp only [m,n]
  split_ifs <;> first | rfl | grind

lemma at_pm :
    decode a pp pm {(i,!a i),(j,a j)} x = if pm i j x then !a x else a x := by
  have m : ∀ u : X, (u,!a u) ∈ ({(i,!a i),(j,a j)} : Finset (X × Bool)) ↔ u = i := by
    intro u
    simp [Prod.mk.injEq]
    grind
  have n : ∀ u : X, (u,a u) ∈ ({(i,!a i),(j,a j)} : Finset (X × Bool)) ↔ u = j := by
    intro u
    simp [Prod.mk.injEq]
    grind
  simp [decode,m,n]

lemma pair_transfer {K : Set (X → Bool)}
    (sym : ∀ i j x, pp i j x → pp j i x)
    (cover : ∀ h ∈ K, ∀ P N : Finset X, Agrees P N (pos a h) →
      2 ≤ P.card + N.card → Hit pp pm P N) : Pairs K := by
  refine ⟨decode a pp pm,?_⟩
  rintro S ⟨h,hK,fit⟩ hS
  let P := (S.image Prod.fst).filter (pos a h)
  let N := (S.image Prod.fst).filter (fun x => ¬ pos a h x)
  have aS : Agrees P N (pos a h) :=
    ⟨fun _ u => (Finset.mem_filter.mp u).2,fun _ u => (Finset.mem_filter.mp u).2⟩
  have hmem : ∀ x b, (x,b) ∈ S → x ∈ P ∨ x ∈ N := by
    intro x b hb
    have e : x ∈ S.image Prod.fst := Finset.mem_image_of_mem _ hb
    by_cases z : pos a h x
    · exact .inl (Finset.mem_filter.mpr ⟨e,z⟩)
    · exact .inr (Finset.mem_filter.mpr ⟨e,z⟩)
  have incl : ∀ x ∈ S.image Prod.fst, (x,h x) ∈ S := by
    intro x hx
    obtain ⟨⟨u,v⟩,hu,rfl⟩ := Finset.mem_image.mp hx
    change (u,h u) ∈ S
    rwa [fit u v hu]
  have plus : ∀ i ∈ P, (i,!a i) ∈ S := by
    intro t ht
    rw [pos_flip (aS.1 t ht)]
    exact incl _ (Finset.mem_filter.mp ht).1
  have minus : ∀ i ∈ N, (i,a i) ∈ S := by
    intro t ht
    rw [← neg_eq (aS.2 t ht)]
    exact incl _ (Finset.mem_filter.mp ht).1
  have large : 2 ≤ P.card + N.card := by
    have hu : S ⊆ (P.image (fun i => (i,!a i))) ∪ (N.image (fun i => (i,a i))) := by
      rintro ⟨u,v⟩ huv
      rw [← fit u v huv]
      rcases hmem u v huv with e|e
      · exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨u,e,by rw [pos_flip (aS.1 u e)]⟩)
      · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨u,e,by rw [neg_eq (aS.2 u e)]⟩)
    exact hS.trans ((Finset.card_le_card hu).trans ((Finset.card_union_le _ _).trans
      (Nat.add_le_add Finset.card_image_le Finset.card_image_le)))
  have correct {T : Finset (X × Bool)} {r : X → Prop}
      (ag : Agrees P N r)
      (d : ∀ x, decode a pp pm T x = if r x then !a x else a x) : Fits (decode a pp pm T) S := by
    intro t b ht
    rw [d, ← fit t b ht]
    rcases hmem t b ht with e|e
    · rw [ite_eq_left (ag.1 t e), pos_flip (aS.1 t e)]
    · rw [ite_eq_right (ag.2 t e), neg_eq (aS.2 t e)]
  rcases cover h hK P N aS large with ⟨i,hi,j,hj,ne,ag⟩ | ⟨i,hi,j,hj,ag⟩ | empty
  · refine ⟨{(i,!a i),(j,!a j)}, Finset.mem_powersetCard.mpr ⟨?_,?_⟩,
        correct ag (fun _ => at_pp sym ne)⟩
    · simp [Finset.insert_subset_iff, plus i hi, plus j hj]
    · exact Finset.card_pair (fun eq => ne (congrArg Prod.fst eq))
  · refine ⟨{(i,!a i),(j,a j)}, Finset.mem_powersetCard.mpr ⟨?_,?_⟩,
        correct ag (fun _ => at_pm)⟩
    · simp [Finset.insert_subset_iff, plus i hi, minus j hj]
    · exact Finset.card_pair (by simp [Prod.mk.injEq];grind)
  · obtain ⟨T,_,hTS,hc⟩ := Finset.exists_subsuperset_card_eq (Finset.empty_subset S) (by simp : (∅ : Finset (X × Bool)).card ≤ 2) hS
    have unable : ∀ i, (i,!a i) ∉ T := by
      intro i hi
      have hiS := hTS hi
      have ei : i ∈ P := Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ hiS, by
        unfold pos
        rw [fit i _ hiS]
        exact Bool.not_ne_self _⟩
      simp [empty] at ei
    refine ⟨T,Finset.mem_powersetCard.mpr ⟨hTS,hc⟩,?_⟩
    intro t b ht
    have n : t ∈ N := (hmem t b ht).resolve_left (by simp [empty])
    simp [decode,unable,← fit t b ht,neg_eq (aS.2 t n)]

end
end PairCompression

namespace PairCompression
noncomputable section
open scoped Classical
variable {X : Type}

def edge (r s i j : X) : Prop := i = r ∧ j = s ∨ i = s ∧ j = r

def give (a : X → Bool) (H : Set (X → Bool)) (f : X → Bool) (r s : X) : Rule X :=
  fun i j x => forced a H i j x ∨ (edge r s i j ∧ pos a f x)

def save (a : X → Bool) (H : Set (X → Bool)) (f : X → Bool) (r s : X) : Rule X :=
  fun i j x =>
    if i = r then
      if ¬ forced a H r s j then forced a H r s x else x = i
    else if pos a f i ∧ ¬ pos a f j then pos a f x else x = i

def Basic (a : X → Bool) (H : Set (X → Bool)) (P : Finset X) : Prop :=
  ∃ i ∈ P, ∃ j ∈ P, i ≠ j ∧ ∀ x ∈ P, forced a H i j x

def Patch (a : X → Bool) (H : Set (X → Bool)) (f : X → Bool) (r s : X) : Prop :=
  ∀ P : Finset X, (∀ x ∈ P, pos a f x) → 2 ≤ P.card →
    (r ∈ P ∧ s ∈ P ∧ r ≠ s) ∨ Basic a H P

variable {a h f : X → Bool} {P N : Finset X} {H : Set (X → Bool)} {i j k r s : X}

lemma give_sym (a f : X → Bool) (H : Set (X → Bool)) (r s i j x : X) :
    give a H f r s i j x → give a H f r s j i x := by
  rintro (m|⟨m,n⟩)
  · exact Or.inl fun u hu uj ui => m u hu ui uj
  · exact Or.inr ⟨by unfold edge at *; tauto,n⟩

lemma small_hit (ag : Agrees P N (pos a h)) (len : 2 ≤ P.card + N.card)
    (sm : ¬ 2 ≤ P.card) : Hit (give a H f r s) (save a H f r s) P N := by
  by_cases ep : P = ∅
  · exact Or.inr (Or.inr ep)
  obtain ⟨i,hi⟩ := Finset.nonempty_iff_ne_empty.mpr ep
  have only : ∀ x ∈ P, x = i := fun x hx => Finset.card_le_one.mp (by omega) x hx i hi
  have avoid : ∀ x ∈ N, x ≠ i := by
    intro x hx xi
    exact ag.2 x hx (xi.symm ▸ ag.1 i hi)
  have unit : Agrees P N (fun x => x = i) := ⟨only,avoid⟩
  have hn : N.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨j,hj⟩ := hn
  refine Or.inr (Or.inl ⟨i,hi,?_⟩)
  by_cases ir : i = r
  · subst i
    by_cases cut : ∃ z ∈ N, forced a H r s z
    · obtain ⟨z,hz,cz⟩ := cut
      exact ⟨z,hz,by simpa [Agrees,save,cz] using unit⟩
    · push Not at cut
      refine ⟨j,hj,?_⟩
      have ok : Agrees P N (forced a H r s) := by
        refine ⟨?_,cut⟩
        intro x hx u hu ur _
        rw [only x hx]
        exact ur
      simpa [Agrees,save,cut j hj] using ok
  · by_cases pi : pos a f i
    · by_cases cut : ∃ z ∈ N, pos a f z
      · obtain ⟨z,hz,pz⟩ := cut
        exact ⟨z,hz,by simpa [Agrees,save,ir,pz] using unit⟩
      · push Not at cut
        have ok : Agrees P N (pos a f) :=
          ⟨fun x hx => (only x hx).symm ▸ pi,cut⟩
        exact ⟨j,hj,by simpa [Agrees,save,ir,pi,cut j hj] using ok⟩
    · exact ⟨j,hj,by simpa [Agrees,save,ir,pi] using unit⟩

lemma old_hit [Finite X] (good : VC2 (aug H a)) (hh : h ∈ H) (ag : Agrees P N (pos a h))
    (large : 2 ≤ P.card) : Hit (give a H f r s) (save a H f r s) P N := by
  obtain ⟨i,hi,j,hj,ij,mn⟩ := pair_min a H large
  have here : h ∈ cell a H i j := cell_iff.mpr ⟨hh,ag.1 i hi,ag.1 j hj⟩
  have yes : ∀ x ∈ P, forced a H i j x :=
    fun x hx => min_cell_forced good hi hj hx mn ⟨h,here,ag.1 x hx⟩
  have no : ∀ x ∈ N, ¬ forced a H i j x :=
    fun x hx u => ag.2 x hx (u h hh (ag.1 i hi) (ag.1 j hj))
  by_cases bad : ∃ k ∈ N, give a H f r s i j k
  · obtain ⟨k,hk,err⟩ := bad
    have de := (Or.resolve_left err (no k hk)).1
    have pr : r ∈ P := by unfold edge at de;grind
    have eq : forced a H r s = forced a H i j := by
      rcases de with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · rfl
      · funext x;apply propext
        exact ⟨fun u g hg gi gj => u g hg gj gi,fun u g hg gj gi => u g hg gi gj⟩
    refine Or.inr (Or.inl ⟨r,pr,k,hk,?_⟩)
    simpa [Agrees,save,eq,no k hk] using (show Agrees P N (forced a H i j) from ⟨yes,no⟩)
  · push Not at bad
    exact Or.inl ⟨i,hi,j,hj,ij,fun x hx => Or.inl (yes x hx),bad⟩

lemma special_hit (patch : Patch a H f r s) (ag : Agrees P N (pos a f)) (large : 2 ≤ P.card) :
    Hit (give a H f r s) (save a H f r s) P N := by
  by_cases hn : N.Nonempty
  · obtain ⟨k,hk⟩ := hn
    obtain ⟨i,hi,j,hj,ij⟩ := Finset.one_lt_card.mp large
    obtain ⟨u,hu,ur⟩ : ∃ u ∈ P, u ≠ r := by
      by_cases m : i = r
      · exact ⟨j,hj,fun q => ij (m.trans q.symm)⟩
      · exact ⟨i,hi,m⟩
    refine Or.inr (Or.inl ⟨u,hu,k,hk,?_⟩)
    simpa [Agrees,save,ur,ag.1 u hu,ag.2 k hk] using ag
  · have no : ∀ x ∈ N, False := fun x hx => hn ⟨x,hx⟩
    rcases patch P ag.1 large with ⟨hr,hs,rs⟩|⟨i,hi,j,hj,ne,cov⟩
    · exact Or.inl ⟨r,hr,s,hs,rs,fun x hx => Or.inr ⟨Or.inl ⟨rfl,rfl⟩,ag.1 x hx⟩,
        fun x hx => (no x hx).elim⟩
    · exact Or.inl ⟨i,hi,j,hj,ne,fun x hx => Or.inl (cov x hx),fun x hx => (no x hx).elim⟩

theorem one_pair_repair [Finite X] (good : VC2 (aug H a)) (patch : Patch a H f r s) :
    Pairs (insert f H) := by
  apply pair_transfer (a := a) (pp := give a H f r s) (pm := save a H f r s)
    (give_sym a f H r s)
  intro h hh P N ag len
  by_cases lg : 2 ≤ P.card
  · rcases hh with hEq|hH
    · subst h
      exact special_hit patch ag lg
    · exact old_hit good hH ag lg
  · exact small_hit ag len lg
end
end PairCompression

namespace PairCompression
noncomputable section
open scoped Classical
variable {X : Type} [Finite X] {a f : X → Bool} {H : Set (X → Bool)}

def Covered (a : X → Bool) (H : Set (X → Bool)) (D : Finset X) :=
  ∃ h ∈ H, ∀ x ∈ D, pos a h x

lemma triples_basic (good : VC2 (aug H a)) {P : Finset X} (large : 2 ≤ P.card)
    (tr : ∀ D ⊆ P, D.card = 3 → Covered a H D) : Basic a H P := by
  obtain ⟨i,hi,j,hj,ne,mn⟩ := pair_min a H large
  refine ⟨i,hi,j,hj,ne,?_⟩
  intro k hk
  by_cases h : i = k
  · subst k
    exact fun _ _ u _ => u
  by_cases q : j = k
  · subst k
    exact fun _ _ _ u => u
  obtain ⟨w,hw,hit⟩ := tr {i,j,k} (by intro x hx; simp at hx;rcases hx with rfl|rfl|rfl <;> assumption) (by simp [ne,h,q])
  exact min_cell_forced good hi hj hk mn
    ⟨w,cell_iff.mpr ⟨hw,hit i (by simp),hit j (by simp)⟩,hit k (by simp)⟩

theorem common_pair (good : VC2 (aug H a)) (r s : X)
    (cover : ∀ D : Finset X, D.card = 3 → (∀ x ∈ D, pos a f x) →
      ¬ Covered a H D → r ∈ D ∧ s ∈ D ∧ r ≠ s) :
    Pairs (insert f H) := by
  apply one_pair_repair (f := f) (r := r) (s := s) good
  intro P pf large
  by_cases c : ∃ D ⊆ P, D.card = 3 ∧ ¬ Covered a H D
  · obtain ⟨D,sd,lc,no⟩ := c
    obtain ⟨rD,sD,ne⟩ := cover D lc (fun x hx => pf x (sd hx)) no
    exact Or.inl ⟨sd rD,sd sD,ne⟩
  · exact Or.inr (triples_basic good large fun D sd lc => by
      by_contra u
      exact c ⟨D,sd,lc,u⟩)

/-- Adding any row at distance at most three from the baseline preserves two-point compression. -/
theorem short_exception (good : VC2 (aug H a))
    (few : ∀ D : Finset X, (∀ x ∈ D, pos a f x) → D.card ≤ 3) :
    Pairs (insert f H) := by
  cases isEmpty_or_nonempty X with
  | inl hX =>
    refine ⟨fun _ => f,?_⟩
    intro S hs l
    obtain ⟨p,_,_⟩ := Finset.one_lt_card.mp l
    exact isEmptyElim p.1
  | inr hX =>
    let F := (Set.toFinite {x | pos a f x}).toFinset
    have sub : ∀ D : Finset X, (∀ x ∈ D, pos a f x) → D ⊆ F := by
      intro D pd x hx
      simpa [F] using pd x hx
    have bound : F.card ≤ 3 := few F (by simp [F])
    by_cases large : 2 ≤ F.card
    · obtain ⟨i,hi,j,hj,ne⟩ := Finset.one_lt_card.mp large
      apply common_pair good i j
      intro D size pd _
      have eq : D = F := Finset.eq_of_subset_of_card_le (sub D pd) (by omega)
      exact eq.symm ▸ (show i ∈ F ∧ j ∈ F ∧ i ≠ j from ⟨hi,hj,ne⟩)
    · obtain ⟨x⟩ := hX
      apply common_pair good x x
      intro D size pd _
      have := Finset.card_le_card (sub D pd)
      omega
end
end PairCompression

namespace PairCompression
noncomputable section
open scoped Classical
variable {X : Type} {a h f : X → Bool} {H : Set (X → Bool)}
variable {P N : Finset X} {c : X → X → Prop}

/-- An endpoint can take charge of all the pairs with the same closure. -/
def linked (a : X → Bool) (H : Set (X → Bool)) (c : X → X → Prop) (i j : X) : Prop :=
  c i = forced a H i j ∨ c j = forced a H j i

def mark (a : X → Bool) (H : Set (X → Bool)) (f : X → Bool)
    (c : X → X → Prop) : Rule X :=
  fun i j x => forced a H i j x ∨ (linked a H c i j ∧ pos a f x)

def fallback (c : X → X → Prop) : Rule X :=
  fun i k x => if c i k then x = i else c i x

lemma rev_pair (a : X → Bool) (H : Set (X → Bool)) (i j : X) :
    forced a H i j = forced a H j i := by
  funext x
  apply propext
  exact ⟨fun u g hg gj gi => u g hg gi gj, fun u g hg gi gj => u g hg gj gi⟩

lemma mark_swap (a f : X → Bool) (H : Set (X → Bool)) (c : X → X → Prop)
    (i j x : X) : mark a H f c i j x → mark a H f c j i x := by
  unfold mark
  rw [rev_pair a H i j]
  unfold linked
  tauto

lemma singleton_safe (self : ∀ i, c i i) (ag : Agrees P N (pos a h))
    (len : 2 ≤ P.card + N.card) (sm : ¬ 2 ≤ P.card) :
    Hit (mark a H f c) (fallback c) P N := by
  by_cases ep : P = ∅
  · exact Or.inr (Or.inr ep)
  obtain ⟨i,hi⟩ := Finset.nonempty_iff_ne_empty.mpr ep
  have only : ∀ x ∈ P, x = i := fun x hx => Finset.card_le_one.mp (by omega) x hx i hi
  have unit : Agrees P N (fun x => x = i) :=
    ⟨only,fun x hx e => ag.2 x hx (e.symm ▸ ag.1 i hi)⟩
  refine Or.inr (Or.inl ⟨i,hi,?_⟩)
  by_cases cut : ∃ z ∈ N, c i z
  · obtain ⟨z,hz,cz⟩ := cut
    exact ⟨z,hz,by simpa [fallback,cz,Agrees] using unit⟩
  · push Not at cut
    obtain ⟨j,hj⟩ := Finset.card_pos.mp (show 0 < N.card by omega)
    have ok : Agrees P N (c i) := ⟨fun x hx => (only x hx).symm ▸ self i,cut⟩
    exact ⟨j,hj,by simpa [fallback,cut j hj,Agrees] using ok⟩

lemma marked_old [Finite X] (good : VC2 (aug H a)) (hh : h ∈ H)
    (ag : Agrees P N (pos a h)) (large : 2 ≤ P.card) :
    Hit (mark a H f c) (fallback c) P N := by
  obtain ⟨i,hi,j,hj,ij,mn⟩ := pair_min a H large
  have here : h ∈ cell a H i j := cell_iff.mpr ⟨hh,ag.1 i hi,ag.1 j hj⟩
  have yes : ∀ x ∈ P, forced a H i j x :=
    fun x hx => min_cell_forced good hi hj hx mn ⟨h,here,ag.1 x hx⟩
  have no : ∀ x ∈ N, ¬ forced a H i j x :=
    fun x hx u => ag.2 x hx (u h hh (ag.1 i hi) (ag.1 j hj))
  by_cases bad : ∃ k ∈ N, mark a H f c i j k
  · obtain ⟨k,hk,err⟩ := bad
    have link := (Or.resolve_left err (no k hk)).1
    obtain ⟨r,hr,er⟩ : ∃ r ∈ P, c r = forced a H i j := by
      rcases link with e|e
      · exact ⟨i,hi,e⟩
      · exact ⟨j,hj,e.trans (rev_pair a H j i)⟩
    refine Or.inr (Or.inl ⟨r,hr,k,hk,?_⟩)
    simpa [fallback,Agrees,er,no k hk] using (show Agrees P N (forced a H i j) from ⟨yes,no⟩)
  · push Not at bad
    exact Or.inl ⟨i,hi,j,hj,ij,fun x hx => Or.inl (yes x hx),bad⟩

def Marking (a : X → Bool) (H : Set (X → Bool)) (f : X → Bool)
    (c : X → X → Prop) : Prop :=
  (∀ i, c i i) ∧
  (∀ P : Finset X, (∀ x ∈ P, pos a f x) → 2 ≤ P.card →
    (∃ i ∈ P, ∃ j ∈ P, i ≠ j ∧ linked a H c i j) ∨ Basic a H P) ∧
  (∀ P : Finset X, (∀ x ∈ P, pos a f x) → 2 ≤ P.card →
    (∃ i ∈ P, (∀ x ∈ P, c i x) ∧ ∀ x, c i x → pos a f x) ∨
    ∃ i ∈ P, ∃ j ∈ P, i ≠ j ∧ (∀ x ∈ P, forced a H i j x) ∧
      ∀ x, forced a H i j x → pos a f x)

/-- Sufficient conditions for simultaneous repairs at several positive pairs. -/
theorem many_repairs [Finite X] (good : VC2 (aug H a)) (lab : Marking a H f c) :
    Pairs (insert f H) := by
  apply pair_transfer (a := a) (pp := mark a H f c) (pm := fallback c) (mark_swap a f H c)
  intro h hh P N ag len
  by_cases lg : 2 ≤ P.card
  · rcases hh with he|hh
    · subst h
      by_cases hn : N.Nonempty
      · obtain ⟨k,hk⟩ := hn
        rcases lab.2.2 P ag.1 lg with ⟨i,hi,yes,lim⟩ | ⟨i,hi,j,hj,ne,yes,lim⟩
        · have no : ∀ z ∈ N, ¬ c i z := fun z hz e => ag.2 z hz (lim z e)
          refine Or.inr (Or.inl ⟨i,hi,k,hk,?_⟩)
          simpa [fallback,Agrees,no k hk] using (show Agrees P N (c i) from ⟨yes,no⟩)
        · refine Or.inl ⟨i,hi,j,hj,ne,fun x hx => Or.inl (yes x hx),?_⟩
          rintro z hz (e|⟨_,e⟩)
          · exact ag.2 z hz (lim z e)
          · exact ag.2 z hz e
      · have no : ∀ x ∈ N, False := fun x hx => hn ⟨x,hx⟩
        rcases lab.2.1 P ag.1 lg with ⟨i,hi,j,hj,ne,e⟩|⟨i,hi,j,hj,ne,e⟩
        · exact Or.inl ⟨i,hi,j,hj,ne,fun x hx => Or.inr ⟨e,ag.1 x hx⟩,fun x hx => (no x hx).elim⟩
        · exact Or.inl ⟨i,hi,j,hj,ne,fun x hx => Or.inl (e x hx),fun x hx => (no x hx).elim⟩
    · exact marked_old good hh ag lg
  · exact singleton_safe lab.1 ag len lg
end
end PairCompression

#print axioms PairCompression.constant_on_min_pair
#print axioms PairCompression.pair_transfer
#print axioms PairCompression.one_pair_repair
#print axioms PairCompression.common_pair
#print axioms PairCompression.short_exception
#print axioms PairCompression.many_repairs
