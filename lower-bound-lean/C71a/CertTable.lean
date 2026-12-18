module

@[expose] public section

namespace C71a

abbrev RowLED := List (Nat × Int × Int × Int)
abbrev RowLD := List (Nat × Int × Int)
abbrev RowArm := List (Nat × Int × Int × Int × Int)

abbrev r3 (d : Nat) (a b : Int) : Nat × Int × Int := (d, a, b)
abbrev r4 (d : Nat) (a b c : Int) : Nat × Int × Int × Int := (d, a, b, c)
abbrev r5 (d : Nat) (a b c e : Int) : Nat × Int × Int × Int × Int := (d, a, b, c, e)
abbrev o4 (a b c d : Nat) : Nat × Nat × Nat × Nat := (a, b, c, d)
abbrev o6 (a b c d e f : Nat) : Nat × Nat × Nat × Nat × Nat × Nat := (a, b, c, d, e, f)

def L_LIST_0 : List Int := [
  Int.ofNat 0, Int.ofNat 57, Int.ofNat 57, Int.ofNat 22, Int.ofNat 57, Int.ofNat 22, Int.ofNat 22, Int.ofNat 19, Int.ofNat 57, Int.ofNat 22, Int.negSucc 21, Int.negSucc 8, Int.negSucc 21, Int.negSucc 8, Int.negSucc 8, Int.negSucc 7,
  Int.ofNat 57, Int.negSucc 21, Int.ofNat 22, Int.negSucc 8, Int.negSucc 21, Int.negSucc 8, Int.negSucc 8, Int.negSucc 7, Int.ofNat 22, Int.negSucc 8, Int.negSucc 8, Int.ofNat 4, Int.negSucc 8, Int.ofNat 0, Int.ofNat 0, Int.ofNat 1,
  Int.ofNat 57, Int.negSucc 21, Int.negSucc 21, Int.negSucc 8, Int.ofNat 22, Int.negSucc 8, Int.negSucc 8, Int.negSucc 7, Int.ofNat 22, Int.negSucc 8, Int.negSucc 8, Int.ofNat 0, Int.negSucc 8, Int.ofNat 4, Int.ofNat 0, Int.ofNat 1,
  Int.ofNat 22, Int.negSucc 8, Int.negSucc 8, Int.ofNat 0, Int.negSucc 8, Int.ofNat 0, Int.ofNat 4, Int.ofNat 1, Int.ofNat 19, Int.negSucc 7, Int.negSucc 7, Int.ofNat 1, Int.negSucc 7, Int.ofNat 1, Int.ofNat 1, Int.ofNat 2
]
def L_LIST_1 : List Int := [
  Int.ofNat 57, Int.ofNat 22, Int.negSucc 21, Int.negSucc 8, Int.negSucc 21, Int.negSucc 8, Int.negSucc 8, Int.negSucc 7, Int.ofNat 22, Int.ofNat 19, Int.negSucc 8, Int.negSucc 7, Int.negSucc 8, Int.negSucc 7, Int.negSucc 3, Int.negSucc 2,
  Int.negSucc 21, Int.negSucc 8, Int.negSucc 8, Int.ofNat 0, Int.ofNat 19, Int.ofNat 8, Int.ofNat 8, Int.ofNat 5, Int.negSucc 8, Int.negSucc 7, Int.ofNat 0, Int.ofNat 1, Int.ofNat 8, Int.ofNat 5, Int.ofNat 1, Int.ofNat 2,
  Int.negSucc 21, Int.negSucc 8, Int.ofNat 19, Int.ofNat 8, Int.negSucc 8, Int.ofNat 0, Int.ofNat 8, Int.ofNat 5, Int.negSucc 8, Int.negSucc 7, Int.ofNat 8, Int.ofNat 5, Int.ofNat 0, Int.ofNat 1, Int.ofNat 1, Int.ofNat 2,
  Int.negSucc 8, Int.negSucc 3, Int.ofNat 8, Int.ofNat 1, Int.ofNat 8, Int.ofNat 1, Int.negSucc 2, Int.negSucc 1, Int.negSucc 7, Int.negSucc 2, Int.ofNat 5, Int.ofNat 2, Int.ofNat 5, Int.ofNat 2, Int.negSucc 1, Int.negSucc 0
]
def L_LIST_2 : List Int := [
  Int.ofNat 57, Int.negSucc 21, Int.ofNat 22, Int.negSucc 8, Int.negSucc 21, Int.negSucc 8, Int.negSucc 8, Int.negSucc 7, Int.negSucc 21, Int.negSucc 8, Int.negSucc 8, Int.ofNat 0, Int.ofNat 19, Int.ofNat 8, Int.ofNat 8, Int.ofNat 5,
  Int.ofNat 22, Int.negSucc 8, Int.ofNat 19, Int.negSucc 7, Int.negSucc 8, Int.negSucc 3, Int.negSucc 7, Int.negSucc 2, Int.negSucc 8, Int.ofNat 0, Int.negSucc 7, Int.ofNat 1, Int.ofNat 8, Int.ofNat 1, Int.ofNat 5, Int.ofNat 2,
  Int.negSucc 21, Int.ofNat 19, Int.negSucc 8, Int.ofNat 8, Int.negSucc 8, Int.ofNat 8, Int.ofNat 0, Int.ofNat 5, Int.negSucc 8, Int.ofNat 8, Int.negSucc 3, Int.ofNat 1, Int.ofNat 8, Int.negSucc 2, Int.ofNat 1, Int.negSucc 1,
  Int.negSucc 8, Int.ofNat 8, Int.negSucc 7, Int.ofNat 5, Int.ofNat 0, Int.ofNat 1, Int.ofNat 1, Int.ofNat 2, Int.negSucc 7, Int.ofNat 5, Int.negSucc 2, Int.ofNat 2, Int.ofNat 5, Int.negSucc 1, Int.ofNat 2, Int.negSucc 0
]
def L_LIST_3 : List Int := [
  Int.ofNat 22, Int.negSucc 8, Int.negSucc 8, Int.ofNat 4, Int.negSucc 8, Int.ofNat 0, Int.ofNat 0, Int.ofNat 1, Int.negSucc 8, Int.negSucc 7, Int.ofNat 0, Int.ofNat 1, Int.ofNat 8, Int.ofNat 5, Int.ofNat 1, Int.ofNat 2,
  Int.negSucc 8, Int.ofNat 0, Int.negSucc 7, Int.ofNat 1, Int.ofNat 8, Int.ofNat 1, Int.ofNat 5, Int.ofNat 2, Int.ofNat 4, Int.ofNat 1, Int.ofNat 1, Int.ofNat 2, Int.negSucc 2, Int.negSucc 1, Int.negSucc 1, Int.negSucc 0,
  Int.negSucc 8, Int.ofNat 8, Int.ofNat 8, Int.negSucc 2, Int.negSucc 3, Int.ofNat 1, Int.ofNat 1, Int.negSucc 1, Int.ofNat 0, Int.ofNat 5, Int.ofNat 1, Int.negSucc 1, Int.ofNat 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 0,
  Int.ofNat 0, Int.ofNat 1, Int.ofNat 5, Int.negSucc 1, Int.ofNat 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 0, Int.ofNat 1, Int.ofNat 2, Int.ofNat 2, Int.negSucc 0, Int.negSucc 1, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0
]
def L_LIST_4 : List Int := [
  Int.ofNat 57, Int.negSucc 21, Int.negSucc 21, Int.negSucc 8, Int.ofNat 22, Int.negSucc 8, Int.negSucc 8, Int.negSucc 7, Int.negSucc 21, Int.negSucc 8, Int.ofNat 19, Int.ofNat 8, Int.negSucc 8, Int.ofNat 0, Int.ofNat 8, Int.ofNat 5,
  Int.negSucc 21, Int.ofNat 19, Int.negSucc 8, Int.ofNat 8, Int.negSucc 8, Int.ofNat 8, Int.ofNat 0, Int.ofNat 5, Int.negSucc 8, Int.ofNat 8, Int.ofNat 8, Int.negSucc 2, Int.negSucc 3, Int.ofNat 1, Int.ofNat 1, Int.negSucc 1,
  Int.ofNat 22, Int.negSucc 8, Int.negSucc 8, Int.negSucc 3, Int.ofNat 19, Int.negSucc 7, Int.negSucc 7, Int.negSucc 2, Int.negSucc 8, Int.ofNat 0, Int.ofNat 8, Int.ofNat 1, Int.negSucc 7, Int.ofNat 1, Int.ofNat 5, Int.ofNat 2,
  Int.negSucc 8, Int.ofNat 8, Int.ofNat 0, Int.ofNat 1, Int.negSucc 7, Int.ofNat 5, Int.ofNat 1, Int.ofNat 2, Int.negSucc 7, Int.ofNat 5, Int.ofNat 5, Int.negSucc 1, Int.negSucc 2, Int.ofNat 2, Int.ofNat 2, Int.negSucc 0
]
def L_LIST_5 : List Int := [
  Int.ofNat 22, Int.negSucc 8, Int.negSucc 8, Int.ofNat 0, Int.negSucc 8, Int.ofNat 4, Int.ofNat 0, Int.ofNat 1, Int.negSucc 8, Int.negSucc 7, Int.ofNat 8, Int.ofNat 5, Int.ofNat 0, Int.ofNat 1, Int.ofNat 1, Int.ofNat 2,
  Int.negSucc 8, Int.ofNat 8, Int.negSucc 3, Int.ofNat 1, Int.ofNat 8, Int.negSucc 2, Int.ofNat 1, Int.negSucc 1, Int.ofNat 0, Int.ofNat 5, Int.ofNat 1, Int.negSucc 1, Int.ofNat 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 0,
  Int.negSucc 8, Int.ofNat 0, Int.ofNat 8, Int.ofNat 1, Int.negSucc 7, Int.ofNat 1, Int.ofNat 5, Int.ofNat 2, Int.ofNat 4, Int.ofNat 1, Int.negSucc 2, Int.negSucc 1, Int.ofNat 1, Int.ofNat 2, Int.negSucc 1, Int.negSucc 0,
  Int.ofNat 0, Int.ofNat 1, Int.ofNat 1, Int.negSucc 1, Int.ofNat 5, Int.negSucc 1, Int.negSucc 1, Int.negSucc 0, Int.ofNat 1, Int.ofNat 2, Int.negSucc 1, Int.negSucc 0, Int.ofNat 2, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0
]
def L_LIST_6 : List Int := [
  Int.ofNat 22, Int.negSucc 8, Int.negSucc 8, Int.ofNat 0, Int.negSucc 8, Int.ofNat 0, Int.ofNat 4, Int.ofNat 1, Int.negSucc 8, Int.negSucc 3, Int.ofNat 8, Int.ofNat 1, Int.ofNat 8, Int.ofNat 1, Int.negSucc 2, Int.negSucc 1,
  Int.negSucc 8, Int.ofNat 8, Int.negSucc 7, Int.ofNat 5, Int.ofNat 0, Int.ofNat 1, Int.ofNat 1, Int.ofNat 2, Int.ofNat 0, Int.ofNat 1, Int.ofNat 5, Int.negSucc 1, Int.ofNat 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 0,
  Int.negSucc 8, Int.ofNat 8, Int.ofNat 0, Int.ofNat 1, Int.negSucc 7, Int.ofNat 5, Int.ofNat 1, Int.ofNat 2, Int.ofNat 0, Int.ofNat 1, Int.ofNat 1, Int.negSucc 1, Int.ofNat 5, Int.negSucc 1, Int.negSucc 1, Int.negSucc 0,
  Int.ofNat 4, Int.negSucc 2, Int.ofNat 1, Int.negSucc 1, Int.ofNat 1, Int.negSucc 1, Int.ofNat 2, Int.negSucc 0, Int.ofNat 1, Int.negSucc 1, Int.ofNat 2, Int.negSucc 0, Int.ofNat 2, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0
]
def L_LIST_7 : List Int := [
  Int.ofNat 19, Int.negSucc 7, Int.negSucc 7, Int.ofNat 1, Int.negSucc 7, Int.ofNat 1, Int.ofNat 1, Int.ofNat 2, Int.negSucc 7, Int.negSucc 2, Int.ofNat 5, Int.ofNat 2, Int.ofNat 5, Int.ofNat 2, Int.negSucc 1, Int.negSucc 0,
  Int.negSucc 7, Int.ofNat 5, Int.negSucc 2, Int.ofNat 2, Int.ofNat 5, Int.negSucc 1, Int.ofNat 2, Int.negSucc 0, Int.ofNat 1, Int.ofNat 2, Int.ofNat 2, Int.negSucc 0, Int.negSucc 1, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0,
  Int.negSucc 7, Int.ofNat 5, Int.ofNat 5, Int.negSucc 1, Int.negSucc 2, Int.ofNat 2, Int.ofNat 2, Int.negSucc 0, Int.ofNat 1, Int.ofNat 2, Int.negSucc 1, Int.negSucc 0, Int.ofNat 2, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0,
  Int.ofNat 1, Int.negSucc 1, Int.ofNat 2, Int.negSucc 0, Int.ofNat 2, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 2, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 1
]
def L_LIST : List Int := L_LIST_0 ++ L_LIST_1 ++ L_LIST_2 ++ L_LIST_3 ++ L_LIST_4 ++ L_LIST_5 ++ L_LIST_6 ++ L_LIST_7
def E_LIST_0 : List Int := [
  Int.ofNat 9, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 5, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 2, Int.negSucc 0, Int.ofNat 2, Int.negSucc 1, Int.ofNat 1,
  Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 2, Int.negSucc 0, Int.negSucc 1, Int.ofNat 2, Int.ofNat 1, Int.negSucc 0, Int.ofNat 2, Int.ofNat 2, Int.ofNat 5, Int.negSucc 1, Int.negSucc 2, Int.negSucc 2, Int.ofNat 0,
  Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 1, Int.negSucc 0, Int.ofNat 2, Int.ofNat 2, Int.ofNat 1, Int.negSucc 0, Int.ofNat 2, Int.negSucc 1, Int.negSucc 2, Int.ofNat 2, Int.ofNat 5, Int.negSucc 2, Int.ofNat 0,
  Int.negSucc 0, Int.negSucc 1, Int.ofNat 2, Int.negSucc 2, Int.ofNat 2, Int.negSucc 2, Int.ofNat 5, Int.ofNat 0, Int.negSucc 5, Int.ofNat 1, Int.ofNat 1, Int.ofNat 0, Int.ofNat 1, Int.ofNat 0, Int.ofNat 0, Int.ofNat 3
]
def E_LIST_1 : List Int := [
  Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 2, Int.negSucc 0, Int.ofNat 2, Int.negSucc 1, Int.ofNat 1, Int.negSucc 0, Int.negSucc 5, Int.negSucc 1, Int.ofNat 1, Int.negSucc 1, Int.ofNat 1, Int.ofNat 5, Int.ofNat 4,
  Int.negSucc 0, Int.negSucc 1, Int.negSucc 1, Int.negSucc 2, Int.ofNat 6, Int.ofNat 1, Int.ofNat 1, Int.ofNat 0, Int.ofNat 2, Int.ofNat 1, Int.negSucc 2, Int.ofNat 0, Int.ofNat 1, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0,
  Int.negSucc 0, Int.negSucc 1, Int.ofNat 6, Int.ofNat 1, Int.negSucc 1, Int.negSucc 2, Int.ofNat 1, Int.ofNat 0, Int.ofNat 2, Int.ofNat 1, Int.ofNat 1, Int.ofNat 0, Int.negSucc 2, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0,
  Int.negSucc 1, Int.ofNat 5, Int.ofNat 1, Int.ofNat 0, Int.ofNat 1, Int.ofNat 0, Int.negSucc 3, Int.negSucc 0, Int.ofNat 1, Int.ofNat 4, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 1
]
def E_LIST_2 : List Int := [
  Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 2, Int.negSucc 0, Int.negSucc 1, Int.ofNat 2, Int.ofNat 1, Int.negSucc 0, Int.negSucc 1, Int.negSucc 1, Int.negSucc 2, Int.ofNat 6, Int.ofNat 1, Int.ofNat 1, Int.ofNat 0,
  Int.negSucc 0, Int.negSucc 1, Int.negSucc 5, Int.ofNat 1, Int.negSucc 1, Int.ofNat 5, Int.ofNat 1, Int.ofNat 4, Int.ofNat 2, Int.negSucc 2, Int.ofNat 1, Int.ofNat 0, Int.ofNat 1, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0,
  Int.negSucc 0, Int.ofNat 6, Int.negSucc 1, Int.ofNat 1, Int.negSucc 1, Int.ofNat 1, Int.negSucc 2, Int.ofNat 0, Int.negSucc 1, Int.ofNat 1, Int.ofNat 5, Int.ofNat 0, Int.ofNat 1, Int.negSucc 3, Int.ofNat 0, Int.negSucc 0,
  Int.ofNat 2, Int.ofNat 1, Int.ofNat 1, Int.ofNat 0, Int.negSucc 2, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 1, Int.ofNat 0, Int.ofNat 4, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 1
]
def E_LIST_3 : List Int := [
  Int.negSucc 0, Int.ofNat 2, Int.ofNat 2, Int.ofNat 5, Int.negSucc 1, Int.negSucc 2, Int.negSucc 2, Int.ofNat 0, Int.ofNat 2, Int.ofNat 1, Int.negSucc 2, Int.ofNat 0, Int.ofNat 1, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0,
  Int.ofNat 2, Int.negSucc 2, Int.ofNat 1, Int.ofNat 0, Int.ofNat 1, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 5, Int.ofNat 0, Int.ofNat 0, Int.ofNat 3, Int.negSucc 3, Int.negSucc 0, Int.negSucc 0, Int.negSucc 1,
  Int.negSucc 1, Int.ofNat 1, Int.ofNat 1, Int.negSucc 3, Int.ofNat 5, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 2, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 3, Int.ofNat 2,
  Int.negSucc 2, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 3, Int.negSucc 0, Int.ofNat 2, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 1, Int.negSucc 0, Int.ofNat 2, Int.ofNat 2, Int.ofNat 1
]
def E_LIST_4 : List Int := [
  Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 1, Int.negSucc 0, Int.ofNat 2, Int.ofNat 2, Int.ofNat 1, Int.negSucc 0, Int.negSucc 1, Int.ofNat 6, Int.ofNat 1, Int.negSucc 1, Int.negSucc 2, Int.ofNat 1, Int.ofNat 0,
  Int.negSucc 0, Int.ofNat 6, Int.negSucc 1, Int.ofNat 1, Int.negSucc 1, Int.ofNat 1, Int.negSucc 2, Int.ofNat 0, Int.negSucc 1, Int.ofNat 1, Int.ofNat 1, Int.negSucc 3, Int.ofNat 5, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0,
  Int.negSucc 0, Int.negSucc 1, Int.negSucc 1, Int.ofNat 5, Int.negSucc 5, Int.ofNat 1, Int.ofNat 1, Int.ofNat 4, Int.ofNat 2, Int.negSucc 2, Int.ofNat 1, Int.ofNat 0, Int.ofNat 1, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0,
  Int.ofNat 2, Int.ofNat 1, Int.negSucc 2, Int.ofNat 0, Int.ofNat 1, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 1, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 4, Int.negSucc 0, Int.negSucc 0, Int.negSucc 1
]
def E_LIST_5 : List Int := [
  Int.negSucc 0, Int.ofNat 2, Int.negSucc 1, Int.negSucc 2, Int.ofNat 2, Int.ofNat 5, Int.negSucc 2, Int.ofNat 0, Int.ofNat 2, Int.ofNat 1, Int.ofNat 1, Int.ofNat 0, Int.negSucc 2, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0,
  Int.negSucc 1, Int.ofNat 1, Int.ofNat 5, Int.ofNat 0, Int.ofNat 1, Int.negSucc 3, Int.ofNat 0, Int.negSucc 0, Int.negSucc 2, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 3, Int.ofNat 2,
  Int.ofNat 2, Int.negSucc 2, Int.ofNat 1, Int.ofNat 0, Int.ofNat 1, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 5, Int.ofNat 0, Int.negSucc 3, Int.negSucc 0, Int.ofNat 0, Int.ofNat 3, Int.negSucc 0, Int.negSucc 1,
  Int.negSucc 2, Int.ofNat 0, Int.ofNat 0, Int.ofNat 3, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 2, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 2, Int.negSucc 0, Int.negSucc 1, Int.ofNat 2, Int.ofNat 1
]
def E_LIST_6 : List Int := [
  Int.negSucc 0, Int.negSucc 1, Int.ofNat 2, Int.negSucc 2, Int.ofNat 2, Int.negSucc 2, Int.ofNat 5, Int.ofNat 0, Int.negSucc 1, Int.ofNat 5, Int.ofNat 1, Int.ofNat 0, Int.ofNat 1, Int.ofNat 0, Int.negSucc 3, Int.negSucc 0,
  Int.ofNat 2, Int.ofNat 1, Int.ofNat 1, Int.ofNat 0, Int.negSucc 2, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 2, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 3, Int.negSucc 0, Int.ofNat 2,
  Int.ofNat 2, Int.ofNat 1, Int.negSucc 2, Int.ofNat 0, Int.ofNat 1, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 2, Int.ofNat 0, Int.ofNat 0, Int.ofNat 3, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 2,
  Int.ofNat 5, Int.negSucc 3, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 3, Int.negSucc 1, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 2, Int.negSucc 0, Int.ofNat 2, Int.negSucc 1, Int.ofNat 1
]
def E_LIST_7 : List Int := [
  Int.negSucc 5, Int.ofNat 1, Int.ofNat 1, Int.ofNat 0, Int.ofNat 1, Int.ofNat 0, Int.ofNat 0, Int.ofNat 3, Int.ofNat 1, Int.ofNat 4, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 1,
  Int.ofNat 1, Int.ofNat 0, Int.ofNat 4, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 1, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 1, Int.negSucc 0, Int.ofNat 2, Int.ofNat 2, Int.ofNat 1,
  Int.ofNat 1, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 4, Int.negSucc 0, Int.negSucc 0, Int.negSucc 1, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 2, Int.negSucc 0, Int.negSucc 1, Int.ofNat 2, Int.ofNat 1,
  Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 2, Int.negSucc 0, Int.ofNat 2, Int.negSucc 1, Int.ofNat 1, Int.ofNat 3, Int.negSucc 1, Int.negSucc 1, Int.ofNat 1, Int.negSucc 1, Int.ofNat 1, Int.ofNat 1, Int.ofNat 0
]
def E_LIST : List Int := E_LIST_0 ++ E_LIST_1 ++ E_LIST_2 ++ E_LIST_3 ++ E_LIST_4 ++ E_LIST_5 ++ E_LIST_6 ++ E_LIST_7
def D_LIST_0 : List Int := [
  Int.ofNat 0, Int.ofNat 1, Int.ofNat 1, Int.negSucc 1, Int.ofNat 1, Int.negSucc 1, Int.negSucc 1, Int.ofNat 3, Int.ofNat 1, Int.negSucc 1, Int.ofNat 2, Int.negSucc 0, Int.ofNat 2, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0,
  Int.ofNat 1, Int.ofNat 2, Int.negSucc 1, Int.negSucc 0, Int.ofNat 2, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 1, Int.negSucc 0, Int.negSucc 0, Int.ofNat 4, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 1,
  Int.ofNat 1, Int.ofNat 2, Int.ofNat 2, Int.negSucc 0, Int.negSucc 1, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 1, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 4, Int.ofNat 0, Int.ofNat 1,
  Int.negSucc 1, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 4, Int.ofNat 1, Int.ofNat 3, Int.ofNat 0, Int.ofNat 0, Int.ofNat 1, Int.ofNat 0, Int.ofNat 1, Int.ofNat 1, Int.negSucc 5
]
def D_LIST_1 : List Int := [
  Int.ofNat 1, Int.negSucc 1, Int.ofNat 2, Int.negSucc 0, Int.ofNat 2, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 1, Int.ofNat 3, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 3, Int.ofNat 5,
  Int.ofNat 2, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 3, Int.ofNat 0, Int.ofNat 0, Int.negSucc 2, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 1, Int.ofNat 0, Int.negSucc 2, Int.ofNat 1, Int.ofNat 2,
  Int.ofNat 2, Int.negSucc 0, Int.ofNat 3, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 2, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 2, Int.ofNat 0, Int.ofNat 1, Int.ofNat 1, Int.ofNat 2,
  Int.negSucc 0, Int.negSucc 3, Int.ofNat 0, Int.ofNat 1, Int.ofNat 0, Int.ofNat 1, Int.ofNat 5, Int.negSucc 1, Int.ofNat 0, Int.ofNat 5, Int.negSucc 2, Int.ofNat 2, Int.negSucc 2, Int.ofNat 2, Int.negSucc 1, Int.negSucc 0
]
def D_LIST_2 : List Int := [
  Int.ofNat 1, Int.ofNat 2, Int.negSucc 1, Int.negSucc 0, Int.ofNat 2, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 2, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 3, Int.ofNat 0, Int.ofNat 0, Int.negSucc 2,
  Int.negSucc 1, Int.negSucc 0, Int.ofNat 3, Int.ofNat 0, Int.negSucc 0, Int.negSucc 3, Int.ofNat 0, Int.ofNat 5, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 1, Int.ofNat 0, Int.ofNat 1, Int.negSucc 2, Int.ofNat 2,
  Int.ofNat 2, Int.ofNat 3, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 2, Int.negSucc 0, Int.ofNat 0, Int.negSucc 3, Int.ofNat 1, Int.ofNat 0, Int.ofNat 5, Int.ofNat 1, Int.negSucc 1,
  Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 2, Int.ofNat 0, Int.ofNat 1, Int.ofNat 1, Int.ofNat 2, Int.ofNat 0, Int.negSucc 2, Int.ofNat 5, Int.ofNat 2, Int.negSucc 2, Int.negSucc 1, Int.ofNat 2, Int.negSucc 0
]
def D_LIST_3 : List Int := [
  Int.negSucc 1, Int.negSucc 0, Int.negSucc 0, Int.ofNat 4, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 1, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 1, Int.ofNat 0, Int.negSucc 2, Int.ofNat 1, Int.ofNat 2,
  Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 1, Int.ofNat 0, Int.ofNat 1, Int.negSucc 2, Int.ofNat 2, Int.ofNat 4, Int.ofNat 1, Int.ofNat 1, Int.negSucc 5, Int.ofNat 5, Int.negSucc 1, Int.negSucc 1, Int.negSucc 0,
  Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 5, Int.negSucc 3, Int.ofNat 1, Int.ofNat 1, Int.negSucc 1, Int.ofNat 0, Int.negSucc 2, Int.ofNat 1, Int.negSucc 1, Int.ofNat 1, Int.negSucc 1, Int.ofNat 6, Int.negSucc 0,
  Int.ofNat 0, Int.ofNat 1, Int.negSucc 2, Int.negSucc 1, Int.ofNat 1, Int.ofNat 6, Int.negSucc 1, Int.negSucc 0, Int.ofNat 1, Int.ofNat 2, Int.ofNat 2, Int.negSucc 0, Int.negSucc 1, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0
]
def D_LIST_4 : List Int := [
  Int.ofNat 1, Int.ofNat 2, Int.ofNat 2, Int.negSucc 0, Int.negSucc 1, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 2, Int.negSucc 0, Int.ofNat 3, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 2,
  Int.ofNat 2, Int.ofNat 3, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 2, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 5, Int.negSucc 3, Int.ofNat 1, Int.ofNat 1, Int.negSucc 1,
  Int.negSucc 1, Int.negSucc 0, Int.negSucc 0, Int.negSucc 3, Int.ofNat 3, Int.ofNat 0, Int.ofNat 0, Int.ofNat 5, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 1, Int.ofNat 0, Int.ofNat 1, Int.negSucc 2, Int.ofNat 2,
  Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 1, Int.ofNat 0, Int.negSucc 2, Int.ofNat 1, Int.ofNat 2, Int.ofNat 0, Int.negSucc 2, Int.negSucc 2, Int.negSucc 1, Int.ofNat 5, Int.ofNat 2, Int.ofNat 2, Int.negSucc 0
]
def D_LIST_5 : List Int := [
  Int.negSucc 1, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 4, Int.ofNat 0, Int.ofNat 1, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 2, Int.ofNat 0, Int.ofNat 1, Int.ofNat 1, Int.ofNat 2,
  Int.negSucc 0, Int.ofNat 0, Int.negSucc 3, Int.ofNat 1, Int.ofNat 0, Int.ofNat 5, Int.ofNat 1, Int.negSucc 1, Int.ofNat 0, Int.negSucc 2, Int.ofNat 1, Int.negSucc 1, Int.ofNat 1, Int.negSucc 1, Int.ofNat 6, Int.negSucc 0,
  Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 1, Int.ofNat 0, Int.ofNat 1, Int.negSucc 2, Int.ofNat 2, Int.ofNat 4, Int.ofNat 1, Int.ofNat 5, Int.negSucc 1, Int.ofNat 1, Int.negSucc 5, Int.negSucc 1, Int.negSucc 0,
  Int.ofNat 0, Int.ofNat 1, Int.ofNat 1, Int.ofNat 6, Int.negSucc 2, Int.negSucc 1, Int.negSucc 1, Int.negSucc 0, Int.ofNat 1, Int.ofNat 2, Int.negSucc 1, Int.negSucc 0, Int.ofNat 2, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0
]
def D_LIST_6 : List Int := [
  Int.negSucc 1, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 4, Int.ofNat 1, Int.negSucc 0, Int.negSucc 3, Int.ofNat 0, Int.ofNat 1, Int.ofNat 0, Int.ofNat 1, Int.ofNat 5, Int.negSucc 1,
  Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 2, Int.ofNat 0, Int.ofNat 1, Int.ofNat 1, Int.ofNat 2, Int.ofNat 0, Int.ofNat 1, Int.negSucc 2, Int.negSucc 1, Int.ofNat 1, Int.ofNat 6, Int.negSucc 1, Int.negSucc 0,
  Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 1, Int.ofNat 0, Int.negSucc 2, Int.ofNat 1, Int.ofNat 2, Int.ofNat 0, Int.ofNat 1, Int.ofNat 1, Int.ofNat 6, Int.negSucc 2, Int.negSucc 1, Int.negSucc 1, Int.negSucc 0,
  Int.ofNat 4, Int.ofNat 5, Int.ofNat 1, Int.negSucc 1, Int.ofNat 1, Int.negSucc 1, Int.negSucc 5, Int.negSucc 0, Int.ofNat 1, Int.negSucc 1, Int.ofNat 2, Int.negSucc 0, Int.ofNat 2, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0
]
def D_LIST_7 : List Int := [
  Int.ofNat 3, Int.ofNat 0, Int.ofNat 0, Int.ofNat 1, Int.ofNat 0, Int.ofNat 1, Int.ofNat 1, Int.negSucc 5, Int.ofNat 0, Int.ofNat 5, Int.negSucc 2, Int.ofNat 2, Int.negSucc 2, Int.ofNat 2, Int.negSucc 1, Int.negSucc 0,
  Int.ofNat 0, Int.negSucc 2, Int.ofNat 5, Int.ofNat 2, Int.negSucc 2, Int.negSucc 1, Int.ofNat 2, Int.negSucc 0, Int.ofNat 1, Int.ofNat 2, Int.ofNat 2, Int.negSucc 0, Int.negSucc 1, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0,
  Int.ofNat 0, Int.negSucc 2, Int.negSucc 2, Int.negSucc 1, Int.ofNat 5, Int.ofNat 2, Int.ofNat 2, Int.negSucc 0, Int.ofNat 1, Int.ofNat 2, Int.negSucc 1, Int.negSucc 0, Int.ofNat 2, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0,
  Int.ofNat 1, Int.negSucc 1, Int.ofNat 2, Int.negSucc 0, Int.ofNat 2, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 5, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 9
]
def D_LIST : List Int := D_LIST_0 ++ D_LIST_1 ++ D_LIST_2 ++ D_LIST_3 ++ D_LIST_4 ++ D_LIST_5 ++ D_LIST_6 ++ D_LIST_7
def EC_LIST_0 : List Int := [
  Int.ofNat 4, Int.ofNat 4, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 3, Int.negSucc 3, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
  Int.negSucc 0, Int.negSucc 0, Int.ofNat 1, Int.ofNat 1, Int.negSucc 0, Int.negSucc 0, Int.ofNat 1, Int.ofNat 1, Int.ofNat 1, Int.ofNat 1, Int.ofNat 3, Int.ofNat 3, Int.negSucc 2, Int.negSucc 2, Int.negSucc 0, Int.negSucc 0,
  Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 1, Int.ofNat 1, Int.ofNat 1, Int.ofNat 1, Int.ofNat 1, Int.ofNat 1, Int.negSucc 2, Int.negSucc 2, Int.ofNat 3, Int.ofNat 3, Int.negSucc 0, Int.negSucc 0,
  Int.negSucc 1, Int.negSucc 1, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 2, Int.ofNat 2, Int.negSucc 1, Int.negSucc 1, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 2, Int.ofNat 2
]
def EC_LIST_1 : List Int := [
  Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 3, Int.negSucc 3, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 4, Int.ofNat 4,
  Int.negSucc 0, Int.negSucc 0, Int.negSucc 2, Int.negSucc 2, Int.ofNat 3, Int.ofNat 3, Int.ofNat 1, Int.ofNat 1, Int.ofNat 1, Int.ofNat 1, Int.negSucc 0, Int.negSucc 0, Int.ofNat 1, Int.ofNat 1, Int.negSucc 0, Int.negSucc 0,
  Int.negSucc 0, Int.negSucc 0, Int.ofNat 3, Int.ofNat 3, Int.negSucc 2, Int.negSucc 2, Int.ofNat 1, Int.ofNat 1, Int.ofNat 1, Int.ofNat 1, Int.ofNat 1, Int.ofNat 1, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0,
  Int.ofNat 2, Int.ofNat 2, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 1, Int.negSucc 1, Int.ofNat 2, Int.ofNat 2, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 1, Int.negSucc 1
]
def EC_LIST_2 : List Int := [
  Int.negSucc 0, Int.negSucc 0, Int.ofNat 1, Int.ofNat 1, Int.negSucc 0, Int.negSucc 0, Int.ofNat 1, Int.ofNat 1, Int.negSucc 0, Int.negSucc 0, Int.negSucc 2, Int.negSucc 2, Int.ofNat 3, Int.ofNat 3, Int.ofNat 1, Int.ofNat 1,
  Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.ofNat 2, Int.ofNat 2, Int.ofNat 2, Int.ofNat 2, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
  Int.ofNat 2, Int.ofNat 2, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 1, Int.negSucc 1, Int.ofNat 0, Int.ofNat 0, Int.ofNat 2, Int.ofNat 2, Int.negSucc 1, Int.negSucc 1, Int.ofNat 0, Int.ofNat 0,
  Int.ofNat 1, Int.ofNat 1, Int.ofNat 1, Int.ofNat 1, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 1, Int.ofNat 1, Int.ofNat 1, Int.ofNat 1, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0
]
def EC_LIST_3 : List Int := [
  Int.ofNat 1, Int.ofNat 1, Int.ofNat 3, Int.ofNat 3, Int.negSucc 2, Int.negSucc 2, Int.negSucc 0, Int.negSucc 0, Int.ofNat 1, Int.ofNat 1, Int.negSucc 0, Int.negSucc 0, Int.ofNat 1, Int.ofNat 1, Int.negSucc 0, Int.negSucc 0,
  Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 2, Int.ofNat 2, Int.ofNat 2, Int.ofNat 2, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1,
  Int.ofNat 0, Int.ofNat 0, Int.negSucc 1, Int.negSucc 1, Int.ofNat 2, Int.ofNat 2, Int.ofNat 0, Int.ofNat 0, Int.negSucc 1, Int.negSucc 1, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 2, Int.ofNat 2,
  Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 1, Int.ofNat 1, Int.ofNat 1, Int.ofNat 1, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 1, Int.ofNat 1, Int.ofNat 1, Int.ofNat 1
]
def EC_LIST_4 : List Int := [
  Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 1, Int.ofNat 1, Int.ofNat 1, Int.ofNat 1, Int.negSucc 0, Int.negSucc 0, Int.ofNat 3, Int.ofNat 3, Int.negSucc 2, Int.negSucc 2, Int.ofNat 1, Int.ofNat 1,
  Int.ofNat 2, Int.ofNat 2, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 1, Int.negSucc 1, Int.ofNat 0, Int.ofNat 0, Int.negSucc 1, Int.negSucc 1, Int.ofNat 2, Int.ofNat 2, Int.ofNat 0, Int.ofNat 0,
  Int.negSucc 1, Int.negSucc 1, Int.ofNat 2, Int.ofNat 2, Int.negSucc 1, Int.negSucc 1, Int.ofNat 2, Int.ofNat 2, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
  Int.ofNat 1, Int.ofNat 1, Int.negSucc 0, Int.negSucc 0, Int.ofNat 1, Int.ofNat 1, Int.negSucc 0, Int.negSucc 0, Int.ofNat 1, Int.ofNat 1, Int.negSucc 0, Int.negSucc 0, Int.ofNat 1, Int.ofNat 1, Int.negSucc 0, Int.negSucc 0
]
def EC_LIST_5 : List Int := [
  Int.ofNat 1, Int.ofNat 1, Int.negSucc 2, Int.negSucc 2, Int.ofNat 3, Int.ofNat 3, Int.negSucc 0, Int.negSucc 0, Int.ofNat 1, Int.ofNat 1, Int.ofNat 1, Int.ofNat 1, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0,
  Int.ofNat 0, Int.ofNat 0, Int.ofNat 2, Int.ofNat 2, Int.negSucc 1, Int.negSucc 1, Int.ofNat 0, Int.ofNat 0, Int.negSucc 1, Int.negSucc 1, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 2, Int.ofNat 2,
  Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 2, Int.ofNat 2, Int.negSucc 1, Int.negSucc 1, Int.ofNat 2, Int.ofNat 2, Int.negSucc 1, Int.negSucc 1,
  Int.negSucc 0, Int.negSucc 0, Int.ofNat 1, Int.ofNat 1, Int.negSucc 0, Int.negSucc 0, Int.ofNat 1, Int.ofNat 1, Int.negSucc 0, Int.negSucc 0, Int.ofNat 1, Int.ofNat 1, Int.negSucc 0, Int.negSucc 0, Int.ofNat 1, Int.ofNat 1
]
def EC_LIST_6 : List Int := [
  Int.negSucc 1, Int.negSucc 1, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 2, Int.ofNat 2, Int.ofNat 2, Int.ofNat 2, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 1, Int.negSucc 1,
  Int.ofNat 1, Int.ofNat 1, Int.ofNat 1, Int.ofNat 1, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 1, Int.ofNat 1, Int.ofNat 1, Int.ofNat 1,
  Int.ofNat 1, Int.ofNat 1, Int.negSucc 0, Int.negSucc 0, Int.ofNat 1, Int.ofNat 1, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 1, Int.ofNat 1, Int.negSucc 0, Int.negSucc 0, Int.ofNat 1, Int.ofNat 1,
  Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
def EC_LIST_7 : List Int := [
  Int.negSucc 1, Int.negSucc 1, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 2, Int.ofNat 2, Int.ofNat 2, Int.ofNat 2, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 1, Int.negSucc 1,
  Int.ofNat 1, Int.ofNat 1, Int.ofNat 1, Int.ofNat 1, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 1, Int.ofNat 1, Int.ofNat 1, Int.ofNat 1,
  Int.ofNat 1, Int.ofNat 1, Int.negSucc 0, Int.negSucc 0, Int.ofNat 1, Int.ofNat 1, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 1, Int.ofNat 1, Int.negSucc 0, Int.negSucc 0, Int.ofNat 1, Int.ofNat 1,
  Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
def EC_LIST : List Int := EC_LIST_0 ++ EC_LIST_1 ++ EC_LIST_2 ++ EC_LIST_3 ++ EC_LIST_4 ++ EC_LIST_5 ++ EC_LIST_6 ++ EC_LIST_7
def DC_LIST_0 : List Int := [
  Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
  Int.ofNat 1, Int.ofNat 1, Int.negSucc 0, Int.negSucc 0, Int.ofNat 1, Int.ofNat 1, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 1, Int.ofNat 1, Int.negSucc 0, Int.negSucc 0, Int.ofNat 1, Int.ofNat 1,
  Int.ofNat 1, Int.ofNat 1, Int.ofNat 1, Int.ofNat 1, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 1, Int.ofNat 1, Int.ofNat 1, Int.ofNat 1,
  Int.negSucc 1, Int.negSucc 1, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 2, Int.ofNat 2, Int.ofNat 2, Int.ofNat 2, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 1, Int.negSucc 1
]
def DC_LIST_1 : List Int := [
  Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
  Int.ofNat 1, Int.ofNat 1, Int.negSucc 0, Int.negSucc 0, Int.ofNat 1, Int.ofNat 1, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 1, Int.ofNat 1, Int.negSucc 0, Int.negSucc 0, Int.ofNat 1, Int.ofNat 1,
  Int.ofNat 1, Int.ofNat 1, Int.ofNat 1, Int.ofNat 1, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 1, Int.ofNat 1, Int.ofNat 1, Int.ofNat 1,
  Int.negSucc 1, Int.negSucc 1, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 2, Int.ofNat 2, Int.ofNat 2, Int.ofNat 2, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 1, Int.negSucc 1
]
def DC_LIST_2 : List Int := [
  Int.ofNat 1, Int.ofNat 1, Int.negSucc 0, Int.negSucc 0, Int.ofNat 1, Int.ofNat 1, Int.negSucc 0, Int.negSucc 0, Int.ofNat 1, Int.ofNat 1, Int.negSucc 0, Int.negSucc 0, Int.ofNat 1, Int.ofNat 1, Int.negSucc 0, Int.negSucc 0,
  Int.negSucc 1, Int.negSucc 1, Int.ofNat 2, Int.ofNat 2, Int.negSucc 1, Int.negSucc 1, Int.ofNat 2, Int.ofNat 2, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
  Int.ofNat 2, Int.ofNat 2, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 1, Int.negSucc 1, Int.ofNat 0, Int.ofNat 0, Int.negSucc 1, Int.negSucc 1, Int.ofNat 2, Int.ofNat 2, Int.ofNat 0, Int.ofNat 0,
  Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 1, Int.ofNat 1, Int.ofNat 1, Int.ofNat 1, Int.negSucc 0, Int.negSucc 0, Int.ofNat 3, Int.ofNat 3, Int.negSucc 2, Int.negSucc 2, Int.ofNat 1, Int.ofNat 1
]
def DC_LIST_3 : List Int := [
  Int.negSucc 0, Int.negSucc 0, Int.ofNat 1, Int.ofNat 1, Int.negSucc 0, Int.negSucc 0, Int.ofNat 1, Int.ofNat 1, Int.negSucc 0, Int.negSucc 0, Int.ofNat 1, Int.ofNat 1, Int.negSucc 0, Int.negSucc 0, Int.ofNat 1, Int.ofNat 1,
  Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 2, Int.ofNat 2, Int.negSucc 1, Int.negSucc 1, Int.ofNat 2, Int.ofNat 2, Int.negSucc 1, Int.negSucc 1,
  Int.ofNat 0, Int.ofNat 0, Int.ofNat 2, Int.ofNat 2, Int.negSucc 1, Int.negSucc 1, Int.ofNat 0, Int.ofNat 0, Int.negSucc 1, Int.negSucc 1, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 2, Int.ofNat 2,
  Int.ofNat 1, Int.ofNat 1, Int.negSucc 2, Int.negSucc 2, Int.ofNat 3, Int.ofNat 3, Int.negSucc 0, Int.negSucc 0, Int.ofNat 1, Int.ofNat 1, Int.ofNat 1, Int.ofNat 1, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0
]
def DC_LIST_4 : List Int := [
  Int.ofNat 1, Int.ofNat 1, Int.ofNat 1, Int.ofNat 1, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 1, Int.ofNat 1, Int.ofNat 1, Int.ofNat 1, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0,
  Int.ofNat 2, Int.ofNat 2, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 1, Int.negSucc 1, Int.ofNat 0, Int.ofNat 0, Int.ofNat 2, Int.ofNat 2, Int.negSucc 1, Int.negSucc 1, Int.ofNat 0, Int.ofNat 0,
  Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.ofNat 2, Int.ofNat 2, Int.ofNat 2, Int.ofNat 2, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
  Int.negSucc 0, Int.negSucc 0, Int.ofNat 1, Int.ofNat 1, Int.negSucc 0, Int.negSucc 0, Int.ofNat 1, Int.ofNat 1, Int.negSucc 0, Int.negSucc 0, Int.negSucc 2, Int.negSucc 2, Int.ofNat 3, Int.ofNat 3, Int.ofNat 1, Int.ofNat 1
]
def DC_LIST_5 : List Int := [
  Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 1, Int.ofNat 1, Int.ofNat 1, Int.ofNat 1, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 1, Int.ofNat 1, Int.ofNat 1, Int.ofNat 1,
  Int.ofNat 0, Int.ofNat 0, Int.negSucc 1, Int.negSucc 1, Int.ofNat 2, Int.ofNat 2, Int.ofNat 0, Int.ofNat 0, Int.negSucc 1, Int.negSucc 1, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 2, Int.ofNat 2,
  Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 2, Int.ofNat 2, Int.ofNat 2, Int.ofNat 2, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1,
  Int.ofNat 1, Int.ofNat 1, Int.ofNat 3, Int.ofNat 3, Int.negSucc 2, Int.negSucc 2, Int.negSucc 0, Int.negSucc 0, Int.ofNat 1, Int.ofNat 1, Int.negSucc 0, Int.negSucc 0, Int.ofNat 1, Int.ofNat 1, Int.negSucc 0, Int.negSucc 0
]
def DC_LIST_6 : List Int := [
  Int.negSucc 1, Int.negSucc 1, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 2, Int.ofNat 2, Int.negSucc 1, Int.negSucc 1, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 2, Int.ofNat 2,
  Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 1, Int.ofNat 1, Int.ofNat 1, Int.ofNat 1, Int.ofNat 1, Int.ofNat 1, Int.negSucc 2, Int.negSucc 2, Int.ofNat 3, Int.ofNat 3, Int.negSucc 0, Int.negSucc 0,
  Int.negSucc 0, Int.negSucc 0, Int.ofNat 1, Int.ofNat 1, Int.negSucc 0, Int.negSucc 0, Int.ofNat 1, Int.ofNat 1, Int.ofNat 1, Int.ofNat 1, Int.ofNat 3, Int.ofNat 3, Int.negSucc 2, Int.negSucc 2, Int.negSucc 0, Int.negSucc 0,
  Int.ofNat 4, Int.ofNat 4, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 3, Int.negSucc 3, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
def DC_LIST_7 : List Int := [
  Int.ofNat 2, Int.ofNat 2, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 1, Int.negSucc 1, Int.ofNat 2, Int.ofNat 2, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 1, Int.negSucc 1,
  Int.negSucc 0, Int.negSucc 0, Int.ofNat 3, Int.ofNat 3, Int.negSucc 2, Int.negSucc 2, Int.ofNat 1, Int.ofNat 1, Int.ofNat 1, Int.ofNat 1, Int.ofNat 1, Int.ofNat 1, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0,
  Int.negSucc 0, Int.negSucc 0, Int.negSucc 2, Int.negSucc 2, Int.ofNat 3, Int.ofNat 3, Int.ofNat 1, Int.ofNat 1, Int.ofNat 1, Int.ofNat 1, Int.negSucc 0, Int.negSucc 0, Int.ofNat 1, Int.ofNat 1, Int.negSucc 0, Int.negSucc 0,
  Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 3, Int.negSucc 3, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 4, Int.ofNat 4
]
def DC_LIST : List Int := DC_LIST_0 ++ DC_LIST_1 ++ DC_LIST_2 ++ DC_LIST_3 ++ DC_LIST_4 ++ DC_LIST_5 ++ DC_LIST_6 ++ DC_LIST_7

def PAIR_KEYS : List (Int × Int) := [(Int.ofNat 1, Int.ofNat 1), (Int.ofNat 1, Int.ofNat 9), (Int.ofNat 2, Int.negSucc 5), (Int.ofNat 2, Int.ofNat 2), (Int.ofNat 3, Int.negSucc 4), (Int.ofNat 4, Int.ofNat 4), (Int.ofNat 5, Int.negSucc 2), (Int.ofNat 8, Int.ofNat 0), (Int.ofNat 9, Int.ofNat 1), (Int.ofNat 19, Int.ofNat 3), (Int.ofNat 22, Int.negSucc 1), (Int.ofNat 57, Int.ofNat 1)]

def G72_ORBS : List (Nat × Nat × Nat × Nat) := [
  o4 1 9 1 11, o4 3 18 2 10, o4 7 6 3 9, o4 10 18 2 10, o4 11 36 3 8, o4 14 36 3 8, o4 15 36 4 7, o4 27 9 4 5,
  o4 29 36 4 12, o4 31 36 5 0, o4 63 6 6 2, o4 78 9 4 5, o4 79 9 5 4, o4 84 6 3 9, o4 85 36 4 7, o4 87 36 5 6,
  o4 94 36 5 0, o4 95 36 6 3, o4 118 9 5 4, o4 119 36 6 3, o4 127 18 7 0, o4 238 6 6 2, o4 239 18 7 0, o4 255 9 8 12,
  o4 511 1 9 1
]

def D4_ORBS_0 : List (Nat × Nat × Nat × Nat × Nat × Nat) := [
  o6 1 1 1 0 0 11, o6 2 4 0 1 0 11, o6 3 4 1 1 0 10, o6 6 2 0 2 0 10, o6 7 2 1 2 0 9,
  o6 10 4 0 2 0 10, o6 11 4 1 2 0 8, o6 14 4 0 3 0 8, o6 15 4 1 3 0 7, o6 16 4 0 0 1 11,
  o6 17 4 1 0 1 10, o6 18 8 0 1 1 10, o6 19 8 1 1 1 8, o6 20 8 0 1 1 10, o6 21 8 1 1 1 8,
  o6 22 8 0 2 1 8, o6 23 8 1 2 1 7, o6 26 4 0 2 1 8, o6 27 4 1 2 1 5, o6 28 8 0 2 1 8,
  o6 29 8 1 2 1 12, o6 30 8 0 3 1 12, o6 31 8 1 3 1 0, o6 48 4 0 0 2 10, o6 49 4 1 0 2 8
]
def D4_ORBS_1 : List (Nat × Nat × Nat × Nat × Nat × Nat) := [
  o6 50 8 0 1 2 8, o6 51 8 1 1 2 12, o6 54 4 0 2 2 5, o6 55 4 1 2 2 0, o6 56 4 0 1 2 9,
  o6 57 4 1 1 2 7, o6 58 8 0 2 2 7, o6 59 8 1 2 2 0, o6 62 4 0 3 2 0, o6 63 4 1 3 2 2,
  o6 78 1 0 4 0 5, o6 79 1 1 4 0 4, o6 84 4 0 2 1 9, o6 85 4 1 2 1 7, o6 86 8 0 3 1 7,
  o6 87 8 1 3 1 6, o6 94 4 0 4 1 0, o6 95 4 1 4 1 3, o6 112 4 0 1 2 8, o6 113 4 1 1 2 5,
  o6 114 8 0 2 2 7, o6 115 8 1 2 2 0, o6 118 4 0 3 2 4, o6 119 4 1 3 2 3, o6 120 4 0 2 2 7
]
def D4_ORBS_2 : List (Nat × Nat × Nat × Nat × Nat × Nat) := [
  o6 121 4 1 2 2 4, o6 122 8 0 3 2 6, o6 123 8 1 3 2 3, o6 126 4 0 4 2 3, o6 127 4 1 4 2 0,
  o6 160 2 0 0 2 10, o6 161 2 1 0 2 9, o6 162 8 0 1 2 8, o6 163 8 1 1 2 7, o6 166 4 0 2 2 12,
  o6 167 4 1 2 2 6, o6 170 4 0 2 2 5, o6 171 4 1 2 2 0, o6 172 4 0 2 2 7, o6 173 4 1 2 2 4,
  o6 174 8 0 3 2 0, o6 175 8 1 3 2 3, o6 176 4 0 0 3 8, o6 177 4 1 0 3 7, o6 178 8 0 1 3 7,
  o6 179 8 1 1 3 6, o6 180 8 0 1 3 12, o6 181 8 1 1 3 0, o6 182 8 0 2 3 0, o6 183 8 1 2 3 3
]
def D4_ORBS_3 : List (Nat × Nat × Nat × Nat × Nat × Nat) := [
  o6 186 4 0 2 3 4, o6 187 4 1 2 3 3, o6 188 8 0 2 3 6, o6 189 8 1 2 3 3, o6 190 8 0 3 3 3,
  o6 191 8 1 3 3 0, o6 238 2 0 4 2 2, o6 239 2 1 4 2 0, o6 244 4 0 2 3 0, o6 245 4 1 2 3 2,
  o6 246 8 0 3 3 3, o6 247 8 1 3 3 0, o6 254 4 0 4 3 0, o6 255 4 1 4 3 12, o6 432 1 0 0 4 5,
  o6 433 1 1 0 4 4, o6 434 4 0 1 4 0, o6 435 4 1 1 4 3, o6 438 2 0 2 4 2, o6 439 2 1 2 4 0,
  o6 442 4 0 2 4 3, o6 443 4 1 2 4 0, o6 446 4 0 3 4 0, o6 447 4 1 3 4 12, o6 510 1 0 4 4 12
]
def D4_ORBS_4 : List (Nat × Nat × Nat × Nat × Nat × Nat) := [o6 511 1 1 4 4 1]
def D4_ORBS : List (Nat × Nat × Nat × Nat × Nat × Nat) := D4_ORBS_0 ++ D4_ORBS_1 ++ D4_ORBS_2 ++ D4_ORBS_3 ++ D4_ORBS_4

def REP72_LIST_0 : List Nat := [
  0, 1, 1, 3, 1, 3, 3, 7, 1, 3, 10, 11, 10, 11, 14, 15, 1, 10, 3, 11, 10, 14, 11, 15,
  3, 11, 11, 27, 14, 29, 29, 31, 1, 10, 10, 14, 3, 11, 11, 15, 3, 11, 14, 29, 11, 27, 29, 31,
  3, 14, 11, 29, 11, 29, 27, 31, 7, 15, 15, 31, 15, 31, 31, 63, 1, 3, 10, 11, 10, 11, 14, 15,
  3, 7, 14, 15, 14, 15, 78, 79, 10, 14, 14, 29, 84, 85, 85, 87, 11, 15, 29, 31, 85, 87, 94, 95,
  10, 14, 84, 85, 14, 29, 85, 87, 11, 15, 85, 87, 29, 31, 94, 95, 14, 78, 85, 94, 85, 94, 118, 119,
  15, 79, 87, 95, 87, 95, 119, 127
]
def REP72_LIST_1 : List Nat := [
  1, 10, 3, 11, 10, 14, 11, 15, 10, 14, 14, 29, 84, 85, 85, 87, 3, 14, 7, 15, 14, 78, 15, 79,
  11, 29, 15, 31, 85, 94, 87, 95, 10, 84, 14, 85, 14, 85, 29, 87, 14, 85, 78, 94, 85, 118, 94, 119,
  11, 85, 15, 87, 29, 94, 31, 95, 15, 87, 79, 95, 87, 119, 95, 127, 3, 11, 11, 27, 14, 29, 29, 31,
  11, 15, 29, 31, 85, 87, 94, 95, 11, 29, 15, 31, 85, 94, 87, 95, 27, 31, 31, 63, 118, 119, 119, 127,
  14, 85, 85, 118, 78, 94, 94, 119, 29, 87, 94, 119, 94, 119, 238, 239, 29, 94, 87, 119, 94, 238, 119, 239,
  31, 95, 95, 127, 119, 239, 239, 255
]
def REP72_LIST_2 : List Nat := [
  1, 10, 10, 14, 3, 11, 11, 15, 10, 14, 84, 85, 14, 29, 85, 87, 10, 84, 14, 85, 14, 85, 29, 87,
  14, 85, 85, 118, 78, 94, 94, 119, 3, 14, 14, 78, 7, 15, 15, 79, 11, 29, 85, 94, 15, 31, 87, 95,
  11, 85, 29, 94, 15, 87, 31, 95, 15, 87, 87, 119, 79, 95, 95, 127, 3, 11, 14, 29, 11, 27, 29, 31,
  11, 15, 85, 87, 29, 31, 94, 95, 14, 85, 78, 94, 85, 118, 94, 119, 29, 87, 94, 119, 94, 119, 238, 239,
  11, 29, 85, 94, 15, 31, 87, 95, 27, 31, 118, 119, 31, 63, 119, 127, 29, 94, 94, 238, 87, 119, 119, 239,
  31, 95, 119, 239, 95, 127, 239, 255
]
def REP72_LIST_3 : List Nat := [
  3, 14, 11, 29, 11, 29, 27, 31, 14, 78, 85, 94, 85, 94, 118, 119, 11, 85, 15, 87, 29, 94, 31, 95,
  29, 94, 87, 119, 94, 238, 119, 239, 11, 85, 29, 94, 15, 87, 31, 95, 29, 94, 94, 238, 87, 119, 119, 239,
  27, 118, 31, 119, 31, 119, 63, 127, 31, 119, 95, 239, 95, 239, 127, 255, 7, 15, 15, 31, 15, 31, 31, 63,
  15, 79, 87, 95, 87, 95, 119, 127, 15, 87, 79, 95, 87, 119, 95, 127, 31, 95, 95, 127, 119, 239, 239, 255,
  15, 87, 87, 119, 79, 95, 95, 127, 31, 95, 119, 239, 95, 127, 239, 255, 31, 119, 95, 239, 95, 239, 127, 255,
  63, 127, 127, 255, 127, 255, 255, 511
]
def REP72_LIST : List Nat := REP72_LIST_0 ++ REP72_LIST_1 ++ REP72_LIST_2 ++ REP72_LIST_3
def G72_OF_LIST_0 : List Nat := [
  0, 0, 8, 0, 16, 2, 8, 0, 24, 4, 0, 0, 2, 2, 0, 0, 32, 10, 12, 10, 8, 8, 8, 8,
  24, 25, 35, 0, 41, 0, 10, 0, 40, 16, 18, 16, 20, 16, 18, 16, 26, 27, 33, 2, 41, 2, 16, 2,
  32, 25, 33, 8, 43, 18, 8, 8, 24, 25, 33, 25, 41, 27, 33, 0, 48, 6, 1, 1, 3, 3, 1, 1,
  28, 4, 4, 4, 5, 5, 0, 0, 24, 28, 61, 4, 0, 0, 11, 0, 24, 28, 30, 4, 27, 4, 0, 0,
  26, 29, 2, 2, 68, 5, 17, 2, 26, 29, 25, 5, 31, 5, 2, 2, 24, 24, 34, 25, 40, 27, 0, 0,
  24, 24, 25, 25, 27, 27, 25, 0
]
def G72_OF_LIST_1 : List Nat := [
  56, 11, 14, 11, 9, 9, 9, 9, 34, 52, 37, 6, 1, 1, 10, 1, 36, 13, 12, 13, 12, 8, 12, 8,
  34, 28, 37, 13, 33, 10, 13, 10, 32, 8, 36, 8, 69, 19, 12, 8, 32, 24, 32, 35, 42, 8, 33, 8,
  32, 35, 36, 12, 38, 8, 12, 8, 32, 24, 32, 35, 33, 33, 33, 8, 48, 48, 58, 1, 64, 1, 11, 1,
  49, 52, 52, 6, 50, 6, 1, 1, 59, 54, 61, 15, 56, 11, 15, 11, 24, 28, 37, 4, 4, 4, 13, 4,
  65, 51, 57, 17, 64, 64, 66, 17, 24, 28, 34, 28, 65, 53, 0, 0, 34, 24, 37, 37, 67, 9, 60, 9,
  24, 24, 34, 28, 40, 25, 32, 0
]
def G72_OF_LIST_2 : List Nat := [
  64, 17, 19, 17, 22, 17, 19, 17, 40, 53, 3, 3, 44, 7, 16, 3, 42, 9, 60, 9, 45, 18, 14, 9,
  40, 26, 32, 16, 40, 41, 43, 16, 44, 20, 21, 16, 20, 20, 21, 16, 40, 29, 43, 16, 44, 20, 20, 16,
  42, 41, 36, 18, 45, 21, 21, 18, 40, 26, 32, 41, 40, 41, 43, 16, 50, 50, 56, 3, 64, 3, 17, 3,
  51, 53, 48, 7, 53, 7, 3, 3, 57, 49, 56, 58, 67, 9, 56, 9, 26, 29, 59, 52, 40, 29, 1, 1,
  65, 55, 66, 17, 68, 22, 22, 17, 26, 29, 5, 5, 44, 5, 20, 5, 40, 26, 57, 16, 44, 44, 69, 16,
  26, 26, 32, 24, 40, 29, 41, 2
]
def G72_OF_LIST_3 : List Nat := [
  56, 48, 56, 9, 66, 19, 9, 9, 49, 48, 59, 48, 65, 50, 1, 1, 57, 58, 60, 14, 60, 9, 14, 9,
  32, 49, 36, 61, 42, 8, 36, 8, 67, 64, 62, 19, 69, 23, 23, 19, 42, 51, 32, 17, 45, 68, 45, 17,
  32, 12, 36, 12, 45, 21, 12, 12, 32, 24, 32, 33, 42, 40, 36, 8, 48, 48, 56, 48, 64, 50, 56, 1,
  49, 48, 48, 48, 50, 50, 48, 1, 57, 49, 56, 58, 56, 56, 56, 9, 49, 49, 59, 52, 65, 48, 57, 1,
  65, 51, 57, 64, 64, 64, 66, 17, 51, 51, 57, 49, 65, 53, 64, 3, 57, 49, 57, 56, 67, 65, 60, 9,
  24, 24, 32, 24, 40, 26, 32, 0
]
def G72_OF_LIST : List Nat := G72_OF_LIST_0 ++ G72_OF_LIST_1 ++ G72_OF_LIST_2 ++ G72_OF_LIST_3
def REP8_LIST_0 : List Nat := [
  0, 1, 2, 3, 2, 3, 6, 7, 2, 3, 10, 11, 10, 11, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23,
  18, 19, 26, 27, 28, 29, 30, 31, 16, 17, 20, 21, 18, 19, 22, 23, 18, 19, 28, 29, 26, 27, 30, 31,
  48, 49, 50, 51, 50, 51, 54, 55, 56, 57, 58, 59, 58, 59, 62, 63, 2, 3, 10, 11, 10, 11, 14, 15,
  6, 7, 14, 15, 14, 15, 78, 79, 20, 21, 28, 29, 84, 85, 86, 87, 22, 23, 30, 31, 86, 87, 94, 95,
  20, 21, 84, 85, 28, 29, 86, 87, 22, 23, 86, 87, 30, 31, 94, 95, 112, 113, 114, 115, 114, 115, 118, 119,
  120, 121, 122, 123, 122, 123, 126, 127
]
def REP8_LIST_1 : List Nat := [
  16, 17, 18, 19, 20, 21, 22, 23, 20, 21, 28, 29, 84, 85, 86, 87, 48, 49, 56, 57, 112, 113, 120, 121,
  50, 51, 58, 59, 114, 115, 122, 123, 160, 161, 162, 163, 162, 163, 166, 167, 162, 163, 170, 171, 172, 173, 174, 175,
  176, 177, 178, 179, 180, 181, 182, 183, 178, 179, 186, 187, 188, 189, 190, 191, 18, 19, 26, 27, 28, 29, 30, 31,
  22, 23, 30, 31, 86, 87, 94, 95, 50, 51, 58, 59, 114, 115, 122, 123, 54, 55, 62, 63, 118, 119, 126, 127,
  162, 163, 172, 173, 170, 171, 174, 175, 166, 167, 174, 175, 174, 175, 238, 239, 180, 181, 188, 189, 244, 245, 246, 247,
  182, 183, 190, 191, 246, 247, 254, 255
]
def REP8_LIST_2 : List Nat := [
  16, 17, 20, 21, 18, 19, 22, 23, 20, 21, 84, 85, 28, 29, 86, 87, 160, 161, 162, 163, 162, 163, 166, 167,
  162, 163, 172, 173, 170, 171, 174, 175, 48, 49, 112, 113, 56, 57, 120, 121, 50, 51, 114, 115, 58, 59, 122, 123,
  176, 177, 180, 181, 178, 179, 182, 183, 178, 179, 188, 189, 186, 187, 190, 191, 18, 19, 28, 29, 26, 27, 30, 31,
  22, 23, 86, 87, 30, 31, 94, 95, 162, 163, 170, 171, 172, 173, 174, 175, 166, 167, 174, 175, 174, 175, 238, 239,
  50, 51, 114, 115, 58, 59, 122, 123, 54, 55, 118, 119, 62, 63, 126, 127, 180, 181, 244, 245, 188, 189, 246, 247,
  182, 183, 246, 247, 190, 191, 254, 255
]
def REP8_LIST_3 : List Nat := [
  48, 49, 50, 51, 50, 51, 54, 55, 112, 113, 114, 115, 114, 115, 118, 119, 176, 177, 178, 179, 180, 181, 182, 183,
  180, 181, 188, 189, 244, 245, 246, 247, 176, 177, 180, 181, 178, 179, 182, 183, 180, 181, 244, 245, 188, 189, 246, 247,
  432, 433, 434, 435, 434, 435, 438, 439, 434, 435, 442, 443, 442, 443, 446, 447, 56, 57, 58, 59, 58, 59, 62, 63,
  120, 121, 122, 123, 122, 123, 126, 127, 178, 179, 186, 187, 188, 189, 190, 191, 182, 183, 190, 191, 246, 247, 254, 255,
  178, 179, 188, 189, 186, 187, 190, 191, 182, 183, 246, 247, 190, 191, 254, 255, 434, 435, 442, 443, 442, 443, 446, 447,
  438, 439, 446, 447, 446, 447, 510, 511
]
def REP8_LIST : List Nat := REP8_LIST_0 ++ REP8_LIST_1 ++ REP8_LIST_2 ++ REP8_LIST_3
def G8_OF_LIST_0 : List Nat := [
  0, 0, 0, 0, 2, 2, 0, 0, 4, 4, 0, 0, 2, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  4, 4, 0, 0, 0, 0, 0, 0, 2, 2, 2, 2, 2, 2, 2, 2, 5, 5, 2, 2, 2, 2, 2, 2,
  0, 0, 0, 0, 2, 2, 0, 0, 0, 0, 0, 0, 2, 2, 0, 0, 6, 6, 1, 1, 3, 3, 1, 1,
  4, 4, 4, 4, 5, 5, 0, 0, 4, 4, 4, 4, 0, 0, 0, 0, 4, 4, 4, 4, 4, 4, 0, 0,
  5, 5, 2, 2, 5, 5, 2, 2, 5, 5, 5, 5, 5, 5, 2, 2, 0, 0, 0, 0, 2, 2, 0, 0,
  0, 0, 0, 0, 2, 2, 0, 0
]
def G8_OF_LIST_1 : List Nat := [
  1, 1, 1, 1, 1, 1, 1, 1, 6, 6, 6, 6, 1, 1, 1, 1, 4, 4, 4, 4, 4, 4, 4, 4,
  4, 4, 4, 4, 4, 4, 4, 4, 0, 0, 0, 0, 3, 3, 0, 0, 4, 4, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 4, 4, 0, 0, 0, 0, 0, 0, 6, 6, 1, 1, 1, 1, 1, 1,
  6, 6, 6, 6, 6, 6, 1, 1, 6, 6, 6, 6, 6, 6, 6, 6, 4, 4, 4, 4, 4, 4, 4, 4,
  7, 7, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 7, 7, 0, 0, 4, 4, 4, 4, 0, 0, 0, 0,
  4, 4, 4, 4, 4, 4, 0, 0
]
def G8_OF_LIST_2 : List Nat := [
  3, 3, 3, 3, 3, 3, 3, 3, 7, 7, 3, 3, 7, 7, 3, 3, 1, 1, 1, 1, 2, 2, 1, 1,
  5, 5, 2, 2, 2, 2, 2, 2, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5,
  2, 2, 2, 2, 2, 2, 2, 2, 5, 5, 2, 2, 2, 2, 2, 2, 7, 7, 3, 3, 3, 3, 3, 3,
  7, 7, 7, 7, 7, 7, 3, 3, 6, 6, 1, 1, 1, 1, 1, 1, 5, 5, 6, 6, 5, 5, 1, 1,
  7, 7, 7, 7, 7, 7, 7, 7, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 2, 2, 5, 5, 2, 2,
  5, 5, 5, 5, 5, 5, 2, 2
]
def G8_OF_LIST_3 : List Nat := [
  1, 1, 1, 1, 3, 3, 1, 1, 1, 1, 1, 1, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
  6, 6, 6, 6, 1, 1, 1, 1, 3, 3, 3, 3, 3, 3, 3, 3, 7, 7, 3, 3, 7, 7, 3, 3,
  0, 0, 0, 0, 2, 2, 0, 0, 4, 4, 0, 0, 2, 2, 0, 0, 1, 1, 1, 1, 3, 3, 1, 1,
  1, 1, 1, 1, 3, 3, 1, 1, 6, 6, 1, 1, 1, 1, 1, 1, 6, 6, 6, 6, 6, 6, 1, 1,
  7, 7, 3, 3, 3, 3, 3, 3, 7, 7, 7, 7, 7, 7, 3, 3, 6, 6, 1, 1, 3, 3, 1, 1,
  4, 4, 4, 4, 5, 5, 0, 0
]
def G8_OF_LIST : List Nat := G8_OF_LIST_0 ++ G8_OF_LIST_1 ++ G8_OF_LIST_2 ++ G8_OF_LIST_3

def G72_U_LED : RowLED := [r4 0 (Int.ofNat 0) (Int.ofNat 9) (Int.ofNat 0), r4 1 (Int.ofNat 513) (Int.ofNat 0) (Int.ofNat 9), r4 2 (Int.ofNat 0) (Int.negSucc 35) (Int.ofNat 0), r4 3 (Int.negSucc 419) (Int.ofNat 0) (Int.negSucc 35), r4 4 (Int.ofNat 0) (Int.ofNat 54) (Int.ofNat 0), r4 5 (Int.ofNat 198) (Int.ofNat 0) (Int.ofNat 54), r4 6 (Int.ofNat 0) (Int.negSucc 35) (Int.ofNat 0), r4 7 (Int.negSucc 35) (Int.ofNat 0) (Int.negSucc 35), r4 8 (Int.ofNat 0) (Int.ofNat 9) (Int.ofNat 0), r4 9 (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 9)]
def G72_P_LED : RowLED := [r4 0 (Int.ofNat 57) (Int.ofNat 0) (Int.ofNat 1), r4 1 (Int.ofNat 0) (Int.negSucc 7) (Int.ofNat 0), r4 2 (Int.negSucc 139) (Int.ofNat 0) (Int.negSucc 11), r4 3 (Int.ofNat 0) (Int.ofNat 24) (Int.ofNat 0), r4 4 (Int.ofNat 110) (Int.ofNat 0) (Int.ofNat 30), r4 5 (Int.ofNat 0) (Int.negSucc 23) (Int.ofNat 0), r4 6 (Int.negSucc 27) (Int.ofNat 0) (Int.negSucc 27), r4 7 (Int.ofNat 0) (Int.ofNat 8) (Int.ofNat 0), r4 8 (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 9)]
def G72_ROWS_LED_0 : List RowLED := [
  [r4 0 (Int.ofNat 57) (Int.ofNat 0) (Int.ofNat 1), r4 1 (Int.ofNat 0) (Int.negSucc 7) (Int.ofNat 0), r4 2 (Int.negSucc 139) (Int.ofNat 0) (Int.negSucc 11), r4 3 (Int.ofNat 0) (Int.ofNat 24) (Int.ofNat 0), r4 4 (Int.ofNat 110) (Int.ofNat 0) (Int.ofNat 30), r4 5 (Int.ofNat 0) (Int.negSucc 23) (Int.ofNat 0), r4 6 (Int.negSucc 27) (Int.ofNat 0) (Int.negSucc 27), r4 7 (Int.ofNat 0) (Int.ofNat 8) (Int.ofNat 0), r4 8 (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 9)],
  [r4 0 (Int.ofNat 22) (Int.negSucc 0) (Int.negSucc 1), r4 1 (Int.negSucc 34) (Int.negSucc 1) (Int.negSucc 2), r4 2 (Int.negSucc 27) (Int.ofNat 9) (Int.ofNat 4), r4 3 (Int.ofNat 55) (Int.ofNat 4) (Int.ofNat 15), r4 4 (Int.ofNat 6) (Int.negSucc 14) (Int.negSucc 1), r4 5 (Int.negSucc 20) (Int.negSucc 1) (Int.negSucc 20), r4 6 (Int.ofNat 0) (Int.ofNat 7) (Int.ofNat 0), r4 7 (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 9)],
  [r4 0 (Int.ofNat 19) (Int.negSucc 5) (Int.ofNat 3), r4 1 (Int.negSucc 47) (Int.ofNat 6) (Int.ofNat 0), r4 2 (Int.ofNat 27) (Int.ofNat 12) (Int.ofNat 3), r4 3 (Int.ofNat 16) (Int.negSucc 11) (Int.ofNat 0), r4 4 (Int.negSucc 14) (Int.negSucc 5) (Int.negSucc 14), r4 5 (Int.ofNat 0) (Int.ofNat 6) (Int.ofNat 0), r4 6 (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 9)],
  [r4 0 (Int.negSucc 21) (Int.negSucc 0) (Int.ofNat 2), r4 1 (Int.negSucc 34) (Int.ofNat 2) (Int.negSucc 2), r4 2 (Int.ofNat 28) (Int.ofNat 9) (Int.negSucc 3), r4 3 (Int.ofNat 55) (Int.negSucc 3) (Int.ofNat 15), r4 4 (Int.negSucc 5) (Int.negSucc 14) (Int.ofNat 2), r4 5 (Int.negSucc 20) (Int.ofNat 2) (Int.negSucc 20), r4 6 (Int.ofNat 0) (Int.ofNat 7) (Int.ofNat 0), r4 7 (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 9)],
  [r4 0 (Int.negSucc 8) (Int.ofNat 2) (Int.negSucc 0), r4 1 (Int.negSucc 3) (Int.ofNat 2) (Int.ofNat 4), r4 2 (Int.ofNat 23) (Int.ofNat 0) (Int.ofNat 7), r4 3 (Int.ofNat 4) (Int.negSucc 7) (Int.negSucc 3), r4 4 (Int.negSucc 14) (Int.negSucc 1) (Int.negSucc 14), r4 5 (Int.ofNat 0) (Int.ofNat 6) (Int.ofNat 0), r4 6 (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 9)],
  [r4 0 (Int.negSucc 8) (Int.negSucc 1) (Int.negSucc 0), r4 1 (Int.ofNat 4) (Int.ofNat 2) (Int.negSucc 3), r4 2 (Int.ofNat 23) (Int.ofNat 0) (Int.ofNat 7), r4 3 (Int.negSucc 3) (Int.negSucc 7) (Int.ofNat 4), r4 4 (Int.negSucc 14) (Int.ofNat 2) (Int.negSucc 14), r4 5 (Int.ofNat 0) (Int.ofNat 6) (Int.ofNat 0), r4 6 (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 9)],
  [r4 0 (Int.negSucc 7) (Int.ofNat 1) (Int.ofNat 0), r4 1 (Int.ofNat 9) (Int.ofNat 4) (Int.ofNat 1), r4 2 (Int.ofNat 8) (Int.negSucc 5) (Int.ofNat 0), r4 3 (Int.negSucc 9) (Int.negSucc 3) (Int.negSucc 9), r4 4 (Int.ofNat 0) (Int.ofNat 5) (Int.ofNat 0), r4 5 (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 9)],
  [r4 0 (Int.ofNat 4) (Int.ofNat 5) (Int.ofNat 4), r4 1 (Int.ofNat 1) (Int.negSucc 3) (Int.ofNat 9), r4 2 (Int.ofNat 4) (Int.negSucc 1) (Int.negSucc 11), r4 3 (Int.negSucc 9) (Int.negSucc 3) (Int.negSucc 9), r4 4 (Int.ofNat 0) (Int.ofNat 5) (Int.ofNat 0), r4 5 (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 9)],
  [r4 0 (Int.ofNat 0) (Int.negSucc 2) (Int.ofNat 0), r4 1 (Int.ofNat 9) (Int.ofNat 0) (Int.ofNat 1), r4 2 (Int.ofNat 0) (Int.negSucc 1) (Int.ofNat 0), r4 3 (Int.negSucc 9) (Int.ofNat 0) (Int.negSucc 9), r4 4 (Int.ofNat 0) (Int.ofNat 5) (Int.ofNat 0), r4 5 (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 9)],
  [r4 0 (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1), r4 1 (Int.ofNat 4) (Int.ofNat 0) (Int.negSucc 3), r4 2 (Int.negSucc 5) (Int.negSucc 3) (Int.negSucc 5), r4 3 (Int.ofNat 0) (Int.ofNat 4) (Int.ofNat 0), r4 4 (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 9)],
  [r4 0 (Int.ofNat 2) (Int.ofNat 3) (Int.negSucc 5), r4 1 (Int.negSucc 2) (Int.negSucc 5) (Int.negSucc 2), r4 2 (Int.ofNat 0) (Int.ofNat 3) (Int.ofNat 0), r4 3 (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 9)],
  [r4 0 (Int.negSucc 3) (Int.ofNat 5) (Int.negSucc 3), r4 1 (Int.ofNat 1) (Int.ofNat 4) (Int.ofNat 9), r4 2 (Int.negSucc 3) (Int.negSucc 1) (Int.ofNat 12), r4 3 (Int.negSucc 9) (Int.ofNat 4) (Int.negSucc 9), r4 4 (Int.ofNat 0) (Int.ofNat 5) (Int.ofNat 0), r4 5 (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 9)],
  [r4 0 (Int.negSucc 2) (Int.ofNat 4) (Int.ofNat 5), r4 1 (Int.ofNat 8) (Int.negSucc 3) (Int.ofNat 8), r4 2 (Int.negSucc 5) (Int.negSucc 3) (Int.negSucc 5), r4 3 (Int.ofNat 0) (Int.ofNat 4) (Int.ofNat 0), r4 4 (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 9)]
]
def G72_ROWS_LED_1 : List RowLED := [
  [r4 0 (Int.ofNat 19) (Int.ofNat 6) (Int.ofNat 3), r4 1 (Int.ofNat 48) (Int.ofNat 6) (Int.ofNat 0), r4 2 (Int.ofNat 27) (Int.negSucc 11) (Int.ofNat 3), r4 3 (Int.negSucc 15) (Int.negSucc 11) (Int.ofNat 0), r4 4 (Int.negSucc 14) (Int.ofNat 6) (Int.negSucc 14), r4 5 (Int.ofNat 0) (Int.ofNat 6) (Int.ofNat 0), r4 6 (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 9)],
  [r4 0 (Int.ofNat 8) (Int.ofNat 1) (Int.ofNat 0), r4 1 (Int.ofNat 9) (Int.negSucc 3) (Int.ofNat 1), r4 2 (Int.negSucc 7) (Int.negSucc 5) (Int.ofNat 0), r4 3 (Int.negSucc 9) (Int.ofNat 4) (Int.negSucc 9), r4 4 (Int.ofNat 0) (Int.ofNat 5) (Int.ofNat 0), r4 5 (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 9)],
  [r4 0 (Int.ofNat 5) (Int.ofNat 0) (Int.negSucc 2), r4 1 (Int.ofNat 0) (Int.negSucc 3) (Int.ofNat 0), r4 2 (Int.negSucc 5) (Int.ofNat 0) (Int.negSucc 5), r4 3 (Int.ofNat 0) (Int.ofNat 4) (Int.ofNat 0), r4 4 (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 9)],
  [r4 0 (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1), r4 1 (Int.negSucc 3) (Int.ofNat 0) (Int.ofNat 4), r4 2 (Int.negSucc 5) (Int.ofNat 4) (Int.negSucc 5), r4 3 (Int.ofNat 0) (Int.ofNat 4) (Int.ofNat 0), r4 4 (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 9)],
  [r4 0 (Int.ofNat 2) (Int.negSucc 0) (Int.ofNat 2), r4 1 (Int.negSucc 2) (Int.negSucc 1) (Int.negSucc 2), r4 2 (Int.ofNat 0) (Int.ofNat 3) (Int.ofNat 0), r4 3 (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 9)],
  [r4 0 (Int.negSucc 2) (Int.negSucc 3) (Int.ofNat 5), r4 1 (Int.negSucc 7) (Int.negSucc 3) (Int.negSucc 7), r4 2 (Int.negSucc 5) (Int.ofNat 4) (Int.negSucc 5), r4 3 (Int.ofNat 0) (Int.ofNat 4) (Int.ofNat 0), r4 4 (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 9)],
  [r4 0 (Int.negSucc 1) (Int.negSucc 0) (Int.negSucc 1), r4 1 (Int.negSucc 2) (Int.ofNat 2) (Int.negSucc 2), r4 2 (Int.ofNat 0) (Int.ofNat 3) (Int.ofNat 0), r4 3 (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 9)],
  [r4 0 (Int.negSucc 0) (Int.negSucc 1) (Int.negSucc 0), r4 1 (Int.ofNat 0) (Int.ofNat 2) (Int.ofNat 0), r4 2 (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 9)],
  [r4 0 (Int.negSucc 1) (Int.ofNat 3) (Int.ofNat 6), r4 1 (Int.negSucc 2) (Int.ofNat 6) (Int.negSucc 2), r4 2 (Int.ofNat 0) (Int.ofNat 3) (Int.ofNat 0), r4 3 (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 9)],
  [r4 0 (Int.negSucc 0) (Int.ofNat 2) (Int.negSucc 0), r4 1 (Int.ofNat 0) (Int.ofNat 2) (Int.ofNat 0), r4 2 (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 9)],
  [r4 0 (Int.ofNat 0) (Int.ofNat 1) (Int.ofNat 0), r4 1 (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 9)],
  [r4 0 (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 9)]
]
def G72_ROWS_LED : List RowLED := G72_ROWS_LED_0 ++ G72_ROWS_LED_1

def G72_U_LD : RowLD := [r3 1 (Int.ofNat 513) (Int.ofNat 9), r3 3 (Int.negSucc 419) (Int.negSucc 35), r3 5 (Int.ofNat 198) (Int.ofNat 54), r3 7 (Int.negSucc 35) (Int.negSucc 35), r3 9 (Int.ofNat 1) (Int.ofNat 9)]
def G72_P_LD : RowLD := [r3 0 (Int.ofNat 57) (Int.ofNat 1), r3 2 (Int.negSucc 139) (Int.negSucc 11), r3 4 (Int.ofNat 110) (Int.ofNat 30), r3 6 (Int.negSucc 27) (Int.negSucc 27), r3 8 (Int.ofNat 1) (Int.ofNat 9)]
def G72_ROWS_LD_0 : List RowLD := [
  [r3 0 (Int.ofNat 57) (Int.ofNat 1), r3 2 (Int.negSucc 139) (Int.negSucc 11), r3 4 (Int.ofNat 110) (Int.ofNat 30), r3 6 (Int.negSucc 27) (Int.negSucc 27), r3 8 (Int.ofNat 1) (Int.ofNat 9)],
  [r3 0 (Int.ofNat 22) (Int.negSucc 1), r3 1 (Int.negSucc 34) (Int.negSucc 2), r3 2 (Int.negSucc 27) (Int.ofNat 4), r3 3 (Int.ofNat 55) (Int.ofNat 15), r3 4 (Int.ofNat 6) (Int.negSucc 1), r3 5 (Int.negSucc 20) (Int.negSucc 20), r3 7 (Int.ofNat 1) (Int.ofNat 9)],
  [r3 0 (Int.ofNat 19) (Int.ofNat 3), r3 1 (Int.negSucc 47) (Int.ofNat 0), r3 2 (Int.ofNat 27) (Int.ofNat 3), r3 3 (Int.ofNat 16) (Int.ofNat 0), r3 4 (Int.negSucc 14) (Int.negSucc 14), r3 6 (Int.ofNat 1) (Int.ofNat 9)],
  [r3 0 (Int.negSucc 21) (Int.ofNat 2), r3 1 (Int.negSucc 34) (Int.negSucc 2), r3 2 (Int.ofNat 28) (Int.negSucc 3), r3 3 (Int.ofNat 55) (Int.ofNat 15), r3 4 (Int.negSucc 5) (Int.ofNat 2), r3 5 (Int.negSucc 20) (Int.negSucc 20), r3 7 (Int.ofNat 1) (Int.ofNat 9)],
  [r3 0 (Int.negSucc 8) (Int.negSucc 0), r3 1 (Int.negSucc 3) (Int.ofNat 4), r3 2 (Int.ofNat 23) (Int.ofNat 7), r3 3 (Int.ofNat 4) (Int.negSucc 3), r3 4 (Int.negSucc 14) (Int.negSucc 14), r3 6 (Int.ofNat 1) (Int.ofNat 9)],
  [r3 0 (Int.negSucc 8) (Int.negSucc 0), r3 1 (Int.ofNat 4) (Int.negSucc 3), r3 2 (Int.ofNat 23) (Int.ofNat 7), r3 3 (Int.negSucc 3) (Int.ofNat 4), r3 4 (Int.negSucc 14) (Int.negSucc 14), r3 6 (Int.ofNat 1) (Int.ofNat 9)],
  [r3 0 (Int.negSucc 7) (Int.ofNat 0), r3 1 (Int.ofNat 9) (Int.ofNat 1), r3 2 (Int.ofNat 8) (Int.ofNat 0), r3 3 (Int.negSucc 9) (Int.negSucc 9), r3 5 (Int.ofNat 1) (Int.ofNat 9)],
  [r3 0 (Int.ofNat 4) (Int.ofNat 4), r3 1 (Int.ofNat 1) (Int.ofNat 9), r3 2 (Int.ofNat 4) (Int.negSucc 11), r3 3 (Int.negSucc 9) (Int.negSucc 9), r3 5 (Int.ofNat 1) (Int.ofNat 9)],
  [r3 1 (Int.ofNat 9) (Int.ofNat 1), r3 3 (Int.negSucc 9) (Int.negSucc 9), r3 5 (Int.ofNat 1) (Int.ofNat 9)],
  [r3 0 (Int.ofNat 1) (Int.ofNat 1), r3 1 (Int.ofNat 4) (Int.negSucc 3), r3 2 (Int.negSucc 5) (Int.negSucc 5), r3 4 (Int.ofNat 1) (Int.ofNat 9)],
  [r3 0 (Int.ofNat 2) (Int.negSucc 5), r3 1 (Int.negSucc 2) (Int.negSucc 2), r3 3 (Int.ofNat 1) (Int.ofNat 9)],
  [r3 0 (Int.negSucc 3) (Int.negSucc 3), r3 1 (Int.ofNat 1) (Int.ofNat 9), r3 2 (Int.negSucc 3) (Int.ofNat 12), r3 3 (Int.negSucc 9) (Int.negSucc 9), r3 5 (Int.ofNat 1) (Int.ofNat 9)],
  [r3 0 (Int.negSucc 2) (Int.ofNat 5), r3 1 (Int.ofNat 8) (Int.ofNat 8), r3 2 (Int.negSucc 5) (Int.negSucc 5), r3 4 (Int.ofNat 1) (Int.ofNat 9)]
]
def G72_ROWS_LD_1 : List RowLD := [
  [r3 0 (Int.ofNat 19) (Int.ofNat 3), r3 1 (Int.ofNat 48) (Int.ofNat 0), r3 2 (Int.ofNat 27) (Int.ofNat 3), r3 3 (Int.negSucc 15) (Int.ofNat 0), r3 4 (Int.negSucc 14) (Int.negSucc 14), r3 6 (Int.ofNat 1) (Int.ofNat 9)],
  [r3 0 (Int.ofNat 8) (Int.ofNat 0), r3 1 (Int.ofNat 9) (Int.ofNat 1), r3 2 (Int.negSucc 7) (Int.ofNat 0), r3 3 (Int.negSucc 9) (Int.negSucc 9), r3 5 (Int.ofNat 1) (Int.ofNat 9)],
  [r3 0 (Int.ofNat 5) (Int.negSucc 2), r3 2 (Int.negSucc 5) (Int.negSucc 5), r3 4 (Int.ofNat 1) (Int.ofNat 9)],
  [r3 0 (Int.ofNat 1) (Int.ofNat 1), r3 1 (Int.negSucc 3) (Int.ofNat 4), r3 2 (Int.negSucc 5) (Int.negSucc 5), r3 4 (Int.ofNat 1) (Int.ofNat 9)],
  [r3 0 (Int.ofNat 2) (Int.ofNat 2), r3 1 (Int.negSucc 2) (Int.negSucc 2), r3 3 (Int.ofNat 1) (Int.ofNat 9)],
  [r3 0 (Int.negSucc 2) (Int.ofNat 5), r3 1 (Int.negSucc 7) (Int.negSucc 7), r3 2 (Int.negSucc 5) (Int.negSucc 5), r3 4 (Int.ofNat 1) (Int.ofNat 9)],
  [r3 0 (Int.negSucc 1) (Int.negSucc 1), r3 1 (Int.negSucc 2) (Int.negSucc 2), r3 3 (Int.ofNat 1) (Int.ofNat 9)],
  [r3 0 (Int.negSucc 0) (Int.negSucc 0), r3 2 (Int.ofNat 1) (Int.ofNat 9)],
  [r3 0 (Int.negSucc 1) (Int.ofNat 6), r3 1 (Int.negSucc 2) (Int.negSucc 2), r3 3 (Int.ofNat 1) (Int.ofNat 9)],
  [r3 0 (Int.negSucc 0) (Int.negSucc 0), r3 2 (Int.ofNat 1) (Int.ofNat 9)],
  [r3 1 (Int.ofNat 1) (Int.ofNat 9)],
  [r3 0 (Int.ofNat 1) (Int.ofNat 9)]
]
def G72_ROWS_LD : List RowLD := G72_ROWS_LD_0 ++ G72_ROWS_LD_1

def D4_U_ARM : RowArm := [r5 0 (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 4) (Int.ofNat 0), r5 1 (Int.ofNat 228) (Int.ofNat 4) (Int.ofNat 0) (Int.ofNat 0), r5 2 (Int.negSucc 43) (Int.ofNat 4) (Int.negSucc 7) (Int.ofNat 0), r5 3 (Int.negSucc 35) (Int.negSucc 3) (Int.ofNat 0) (Int.ofNat 0), r5 4 (Int.negSucc 3) (Int.negSucc 3) (Int.ofNat 4) (Int.ofNat 0), r5 5 (Int.ofNat 57) (Int.ofNat 1) (Int.ofNat 4) (Int.ofNat 0), r5 6 (Int.ofNat 88) (Int.negSucc 7) (Int.ofNat 0) (Int.ofNat 0), r5 7 (Int.ofNat 2) (Int.ofNat 2) (Int.negSucc 7) (Int.ofNat 0), r5 8 (Int.negSucc 31) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0), r5 9 (Int.negSucc 2) (Int.ofNat 5) (Int.ofNat 4) (Int.ofNat 0)]
def D4_P0_ARM : RowArm := [r5 0 (Int.ofNat 57) (Int.ofNat 1) (Int.ofNat 4) (Int.ofNat 0), r5 1 (Int.ofNat 88) (Int.negSucc 7) (Int.ofNat 0) (Int.ofNat 0), r5 2 (Int.ofNat 2) (Int.ofNat 2) (Int.negSucc 7) (Int.ofNat 0), r5 3 (Int.negSucc 31) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0), r5 4 (Int.negSucc 2) (Int.ofNat 5) (Int.ofNat 4) (Int.ofNat 0)]
def D4_P1_ARM : RowArm := [r5 0 (Int.ofNat 57) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 0), r5 1 (Int.negSucc 21) (Int.ofNat 2) (Int.negSucc 3) (Int.ofNat 0), r5 2 (Int.negSucc 26) (Int.negSucc 2) (Int.ofNat 0) (Int.ofNat 0), r5 3 (Int.negSucc 3) (Int.negSucc 3) (Int.ofNat 4) (Int.ofNat 0), r5 5 (Int.ofNat 22) (Int.negSucc 1) (Int.ofNat 0) (Int.ofNat 0), r5 6 (Int.ofNat 1) (Int.ofNat 1) (Int.negSucc 3) (Int.ofNat 0), r5 7 (Int.negSucc 23) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0), r5 8 (Int.negSucc 2) (Int.ofNat 5) (Int.ofNat 4) (Int.ofNat 0)]
def D4_P4_ARM : RowArm := [r5 0 (Int.ofNat 57) (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 1), r5 2 (Int.negSucc 25) (Int.negSucc 1) (Int.ofNat 2) (Int.negSucc 1), r5 3 (Int.ofNat 16) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0), r5 4 (Int.ofNat 1) (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 1), r5 5 (Int.negSucc 21) (Int.ofNat 2) (Int.negSucc 0) (Int.ofNat 1), r5 6 (Int.negSucc 35) (Int.negSucc 3) (Int.ofNat 0) (Int.ofNat 0), r5 7 (Int.negSucc 3) (Int.ofNat 4) (Int.ofNat 2) (Int.negSucc 1), r5 8 (Int.ofNat 12) (Int.negSucc 3) (Int.ofNat 0) (Int.ofNat 0), r5 9 (Int.ofNat 2) (Int.ofNat 2) (Int.negSucc 0) (Int.ofNat 1)]
def D4_ROWS_ARM_0 : List RowArm := [
  [r5 0 (Int.ofNat 57) (Int.ofNat 1) (Int.ofNat 4) (Int.ofNat 0), r5 1 (Int.ofNat 88) (Int.negSucc 7) (Int.ofNat 0) (Int.ofNat 0), r5 2 (Int.ofNat 2) (Int.ofNat 2) (Int.negSucc 7) (Int.ofNat 0), r5 3 (Int.negSucc 31) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0), r5 4 (Int.negSucc 2) (Int.ofNat 5) (Int.ofNat 4) (Int.ofNat 0)],
  [r5 0 (Int.ofNat 57) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 0), r5 1 (Int.negSucc 21) (Int.ofNat 2) (Int.negSucc 3) (Int.ofNat 0), r5 2 (Int.negSucc 26) (Int.negSucc 2) (Int.ofNat 0) (Int.ofNat 0), r5 3 (Int.negSucc 3) (Int.negSucc 3) (Int.ofNat 4) (Int.ofNat 0), r5 5 (Int.ofNat 22) (Int.negSucc 1) (Int.ofNat 0) (Int.ofNat 0), r5 6 (Int.ofNat 1) (Int.ofNat 1) (Int.negSucc 3) (Int.ofNat 0), r5 7 (Int.negSucc 23) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0), r5 8 (Int.negSucc 2) (Int.ofNat 5) (Int.ofNat 4) (Int.ofNat 0)],
  [r5 0 (Int.ofNat 22) (Int.negSucc 1) (Int.ofNat 0) (Int.ofNat 0), r5 1 (Int.ofNat 1) (Int.ofNat 1) (Int.negSucc 3) (Int.ofNat 0), r5 2 (Int.negSucc 23) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0), r5 3 (Int.negSucc 2) (Int.ofNat 5) (Int.ofNat 4) (Int.ofNat 0)],
  [r5 0 (Int.ofNat 22) (Int.negSucc 1) (Int.negSucc 3) (Int.ofNat 0), r5 1 (Int.negSucc 17) (Int.negSucc 1) (Int.ofNat 0) (Int.ofNat 0), r5 2 (Int.negSucc 3) (Int.negSucc 3) (Int.ofNat 4) (Int.ofNat 0), r5 5 (Int.ofNat 19) (Int.ofNat 3) (Int.negSucc 3) (Int.ofNat 0), r5 6 (Int.negSucc 15) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0), r5 7 (Int.negSucc 2) (Int.ofNat 5) (Int.ofNat 4) (Int.ofNat 0)],
  [r5 0 (Int.ofNat 19) (Int.ofNat 3) (Int.negSucc 3) (Int.ofNat 0), r5 1 (Int.negSucc 15) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0), r5 2 (Int.negSucc 2) (Int.ofNat 5) (Int.ofNat 4) (Int.ofNat 0)],
  [r5 0 (Int.negSucc 21) (Int.ofNat 2) (Int.ofNat 0) (Int.ofNat 0), r5 1 (Int.negSucc 17) (Int.negSucc 1) (Int.ofNat 0) (Int.ofNat 0), r5 2 (Int.negSucc 3) (Int.negSucc 3) (Int.ofNat 4) (Int.ofNat 0), r5 5 (Int.negSucc 8) (Int.negSucc 0) (Int.ofNat 0) (Int.ofNat 0), r5 6 (Int.negSucc 15) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0), r5 7 (Int.negSucc 2) (Int.ofNat 5) (Int.ofNat 4) (Int.ofNat 0)],
  [r5 0 (Int.negSucc 8) (Int.negSucc 0) (Int.ofNat 0) (Int.ofNat 0), r5 1 (Int.negSucc 15) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0), r5 2 (Int.negSucc 2) (Int.ofNat 5) (Int.ofNat 4) (Int.ofNat 0)],
  [r5 0 (Int.negSucc 8) (Int.negSucc 0) (Int.ofNat 0) (Int.ofNat 0), r5 1 (Int.negSucc 3) (Int.negSucc 3) (Int.ofNat 4) (Int.ofNat 0), r5 5 (Int.negSucc 7) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0), r5 6 (Int.negSucc 2) (Int.ofNat 5) (Int.ofNat 4) (Int.ofNat 0)],
  [r5 0 (Int.negSucc 7) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0), r5 1 (Int.negSucc 2) (Int.ofNat 5) (Int.ofNat 4) (Int.ofNat 0)],
  [r5 0 (Int.ofNat 57) (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 1), r5 2 (Int.negSucc 25) (Int.negSucc 1) (Int.ofNat 2) (Int.negSucc 1), r5 3 (Int.ofNat 16) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0), r5 4 (Int.ofNat 1) (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 1), r5 5 (Int.negSucc 21) (Int.ofNat 2) (Int.negSucc 0) (Int.ofNat 1), r5 6 (Int.negSucc 35) (Int.negSucc 3) (Int.ofNat 0) (Int.ofNat 0), r5 7 (Int.negSucc 3) (Int.ofNat 4) (Int.ofNat 2) (Int.negSucc 1), r5 8 (Int.ofNat 12) (Int.negSucc 3) (Int.ofNat 0) (Int.ofNat 0), r5 9 (Int.ofNat 2) (Int.ofNat 2) (Int.negSucc 0) (Int.ofNat 1)],
  [r5 0 (Int.negSucc 21) (Int.ofNat 2) (Int.negSucc 0) (Int.ofNat 1), r5 1 (Int.negSucc 35) (Int.negSucc 3) (Int.ofNat 0) (Int.ofNat 0), r5 2 (Int.negSucc 3) (Int.ofNat 4) (Int.ofNat 2) (Int.negSucc 1), r5 3 (Int.ofNat 12) (Int.negSucc 3) (Int.ofNat 0) (Int.ofNat 0), r5 4 (Int.ofNat 2) (Int.ofNat 2) (Int.negSucc 0) (Int.ofNat 1)],
  [r5 0 (Int.ofNat 22) (Int.negSucc 1) (Int.ofNat 1) (Int.negSucc 0), r5 1 (Int.negSucc 26) (Int.negSucc 2) (Int.ofNat 1) (Int.negSucc 0), r5 2 (Int.ofNat 8) (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 1), r5 3 (Int.ofNat 1) (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 1), r5 5 (Int.negSucc 8) (Int.negSucc 0) (Int.ofNat 1) (Int.negSucc 0), r5 6 (Int.negSucc 3) (Int.ofNat 4) (Int.ofNat 1) (Int.negSucc 0), r5 7 (Int.ofNat 7) (Int.negSucc 0) (Int.negSucc 0) (Int.ofNat 1), r5 8 (Int.ofNat 2) (Int.ofNat 2) (Int.negSucc 0) (Int.ofNat 1)],
  [r5 0 (Int.negSucc 8) (Int.negSucc 0) (Int.ofNat 1) (Int.negSucc 0), r5 1 (Int.negSucc 3) (Int.ofNat 4) (Int.ofNat 1) (Int.negSucc 0), r5 2 (Int.ofNat 7) (Int.negSucc 0) (Int.negSucc 0) (Int.ofNat 1), r5 3 (Int.ofNat 2) (Int.ofNat 2) (Int.negSucc 0) (Int.ofNat 1)],
  [r5 0 (Int.negSucc 21) (Int.ofNat 2) (Int.negSucc 0) (Int.ofNat 1), r5 1 (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1) (Int.negSucc 0), r5 2 (Int.ofNat 16) (Int.ofNat 0) (Int.ofNat 1) (Int.negSucc 0), r5 3 (Int.ofNat 1) (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 1), r5 5 (Int.negSucc 8) (Int.negSucc 0) (Int.negSucc 0) (Int.ofNat 1), r5 6 (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 1) (Int.negSucc 0), r5 7 (Int.ofNat 11) (Int.negSucc 4) (Int.ofNat 1) (Int.negSucc 0), r5 8 (Int.ofNat 2) (Int.ofNat 2) (Int.negSucc 0) (Int.ofNat 1)],
  [r5 0 (Int.negSucc 8) (Int.negSucc 0) (Int.negSucc 0) (Int.ofNat 1), r5 1 (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 1) (Int.negSucc 0), r5 2 (Int.ofNat 11) (Int.negSucc 4) (Int.ofNat 1) (Int.negSucc 0), r5 3 (Int.ofNat 2) (Int.ofNat 2) (Int.negSucc 0) (Int.ofNat 1)],
  [r5 0 (Int.negSucc 8) (Int.negSucc 0) (Int.ofNat 1) (Int.negSucc 0), r5 1 (Int.ofNat 8) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0), r5 2 (Int.ofNat 1) (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 1), r5 5 (Int.negSucc 7) (Int.ofNat 0) (Int.ofNat 1) (Int.negSucc 0), r5 6 (Int.ofNat 6) (Int.negSucc 1) (Int.ofNat 0) (Int.ofNat 0), r5 7 (Int.ofNat 2) (Int.ofNat 2) (Int.negSucc 0) (Int.ofNat 1)],
  [r5 0 (Int.negSucc 7) (Int.ofNat 0) (Int.ofNat 1) (Int.negSucc 0), r5 1 (Int.ofNat 6) (Int.negSucc 1) (Int.ofNat 0) (Int.ofNat 0), r5 2 (Int.ofNat 2) (Int.ofNat 2) (Int.negSucc 0) (Int.ofNat 1)],
  [r5 0 (Int.negSucc 8) (Int.negSucc 0) (Int.ofNat 3) (Int.ofNat 1), r5 1 (Int.ofNat 0) (Int.ofNat 0) (Int.negSucc 1) (Int.ofNat 2), r5 2 (Int.ofNat 1) (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 1), r5 5 (Int.ofNat 4) (Int.ofNat 4) (Int.ofNat 3) (Int.ofNat 1), r5 6 (Int.ofNat 2) (Int.ofNat 2) (Int.negSucc 1) (Int.ofNat 2), r5 7 (Int.ofNat 2) (Int.ofNat 2) (Int.negSucc 0) (Int.ofNat 1)],
  [r5 0 (Int.ofNat 4) (Int.ofNat 4) (Int.ofNat 3) (Int.ofNat 1), r5 1 (Int.ofNat 2) (Int.ofNat 2) (Int.negSucc 1) (Int.ofNat 2), r5 2 (Int.ofNat 2) (Int.ofNat 2) (Int.negSucc 0) (Int.ofNat 1)],
  [r5 0 (Int.negSucc 8) (Int.negSucc 0) (Int.negSucc 2) (Int.negSucc 0), r5 1 (Int.ofNat 8) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0), r5 2 (Int.ofNat 1) (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 1), r5 5 (Int.ofNat 0) (Int.ofNat 0) (Int.negSucc 2) (Int.negSucc 0), r5 6 (Int.ofNat 6) (Int.negSucc 1) (Int.ofNat 0) (Int.ofNat 0), r5 7 (Int.ofNat 2) (Int.ofNat 2) (Int.negSucc 0) (Int.ofNat 1)]
]
def D4_ROWS_ARM_1 : List RowArm := [
  [r5 0 (Int.ofNat 0) (Int.ofNat 0) (Int.negSucc 2) (Int.negSucc 0), r5 1 (Int.ofNat 6) (Int.negSucc 1) (Int.ofNat 0) (Int.ofNat 0), r5 2 (Int.ofNat 2) (Int.ofNat 2) (Int.negSucc 0) (Int.ofNat 1)],
  [r5 0 (Int.ofNat 0) (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 1), r5 1 (Int.ofNat 1) (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 1), r5 5 (Int.ofNat 1) (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 1), r5 6 (Int.ofNat 2) (Int.ofNat 2) (Int.negSucc 0) (Int.ofNat 1)],
  [r5 0 (Int.ofNat 1) (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 1), r5 1 (Int.ofNat 2) (Int.ofNat 2) (Int.negSucc 0) (Int.ofNat 1)],
  [r5 0 (Int.ofNat 22) (Int.negSucc 1) (Int.negSucc 1) (Int.negSucc 1), r5 1 (Int.negSucc 7) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0), r5 2 (Int.negSucc 3) (Int.ofNat 4) (Int.ofNat 4) (Int.ofNat 4), r5 3 (Int.ofNat 8) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0), r5 4 (Int.negSucc 1) (Int.negSucc 1) (Int.negSucc 1) (Int.negSucc 1), r5 5 (Int.negSucc 8) (Int.negSucc 0) (Int.negSucc 1) (Int.negSucc 1), r5 6 (Int.negSucc 11) (Int.negSucc 3) (Int.ofNat 0) (Int.ofNat 0), r5 7 (Int.ofNat 2) (Int.ofNat 10) (Int.ofNat 4) (Int.ofNat 4), r5 8 (Int.ofNat 4) (Int.negSucc 3) (Int.ofNat 0) (Int.ofNat 0), r5 9 (Int.negSucc 0) (Int.negSucc 0) (Int.negSucc 1) (Int.negSucc 1)],
  [r5 0 (Int.negSucc 8) (Int.negSucc 0) (Int.negSucc 1) (Int.negSucc 1), r5 1 (Int.negSucc 11) (Int.negSucc 3) (Int.ofNat 0) (Int.ofNat 0), r5 2 (Int.ofNat 2) (Int.ofNat 10) (Int.ofNat 4) (Int.ofNat 4), r5 3 (Int.ofNat 4) (Int.negSucc 3) (Int.ofNat 0) (Int.ofNat 0), r5 4 (Int.negSucc 0) (Int.negSucc 0) (Int.negSucc 1) (Int.negSucc 1)],
  [r5 0 (Int.negSucc 8) (Int.negSucc 0) (Int.ofNat 0) (Int.ofNat 0), r5 1 (Int.ofNat 4) (Int.ofNat 4) (Int.ofNat 2) (Int.ofNat 2), r5 2 (Int.ofNat 3) (Int.ofNat 3) (Int.ofNat 0) (Int.ofNat 0), r5 3 (Int.negSucc 1) (Int.negSucc 1) (Int.negSucc 1) (Int.negSucc 1), r5 6 (Int.ofNat 3) (Int.ofNat 3) (Int.ofNat 2) (Int.ofNat 2), r5 7 (Int.ofNat 2) (Int.negSucc 5) (Int.ofNat 0) (Int.ofNat 0), r5 8 (Int.negSucc 0) (Int.negSucc 0) (Int.negSucc 1) (Int.negSucc 1)],
  [r5 1 (Int.ofNat 3) (Int.ofNat 3) (Int.ofNat 2) (Int.ofNat 2), r5 2 (Int.ofNat 2) (Int.negSucc 5) (Int.ofNat 0) (Int.ofNat 0), r5 3 (Int.negSucc 0) (Int.negSucc 0) (Int.negSucc 1) (Int.negSucc 1)],
  [r5 0 (Int.ofNat 4) (Int.ofNat 4) (Int.ofNat 2) (Int.ofNat 2), r5 1 (Int.negSucc 1) (Int.ofNat 6) (Int.ofNat 0) (Int.ofNat 0), r5 2 (Int.negSucc 1) (Int.negSucc 1) (Int.negSucc 1) (Int.negSucc 1), r5 5 (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 2) (Int.ofNat 2), r5 6 (Int.ofNat 0) (Int.negSucc 7) (Int.ofNat 0) (Int.ofNat 0), r5 7 (Int.negSucc 0) (Int.negSucc 0) (Int.negSucc 1) (Int.negSucc 1)],
  [r5 0 (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 2) (Int.ofNat 2), r5 1 (Int.ofNat 0) (Int.negSucc 7) (Int.ofNat 0) (Int.ofNat 0), r5 2 (Int.negSucc 0) (Int.negSucc 0) (Int.negSucc 1) (Int.negSucc 1)],
  [r5 0 (Int.ofNat 19) (Int.ofNat 3) (Int.negSucc 1) (Int.ofNat 2), r5 1 (Int.negSucc 23) (Int.ofNat 0) (Int.ofNat 2) (Int.ofNat 2), r5 2 (Int.ofNat 11) (Int.negSucc 4) (Int.ofNat 2) (Int.negSucc 1), r5 3 (Int.negSucc 1) (Int.negSucc 1) (Int.negSucc 1) (Int.negSucc 1), r5 5 (Int.negSucc 7) (Int.ofNat 0) (Int.negSucc 1) (Int.ofNat 2), r5 6 (Int.negSucc 0) (Int.ofNat 7) (Int.ofNat 2) (Int.ofNat 2), r5 7 (Int.ofNat 6) (Int.negSucc 1) (Int.ofNat 2) (Int.negSucc 1), r5 8 (Int.negSucc 0) (Int.negSucc 0) (Int.negSucc 1) (Int.negSucc 1)],
  [r5 0 (Int.negSucc 7) (Int.ofNat 0) (Int.negSucc 1) (Int.ofNat 2), r5 1 (Int.negSucc 0) (Int.ofNat 7) (Int.ofNat 2) (Int.ofNat 2), r5 2 (Int.ofNat 6) (Int.negSucc 1) (Int.ofNat 2) (Int.negSucc 1), r5 3 (Int.negSucc 0) (Int.negSucc 0) (Int.negSucc 1) (Int.negSucc 1)],
  [r5 0 (Int.negSucc 7) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0), r5 1 (Int.ofNat 6) (Int.negSucc 1) (Int.ofNat 2) (Int.negSucc 1), r5 2 (Int.negSucc 1) (Int.negSucc 1) (Int.negSucc 1) (Int.negSucc 1), r5 5 (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 0), r5 6 (Int.ofNat 4) (Int.negSucc 3) (Int.ofNat 2) (Int.negSucc 1), r5 7 (Int.negSucc 0) (Int.negSucc 0) (Int.negSucc 1) (Int.negSucc 1)],
  [r5 0 (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 0), r5 1 (Int.ofNat 4) (Int.negSucc 3) (Int.ofNat 2) (Int.negSucc 1), r5 2 (Int.negSucc 0) (Int.negSucc 0) (Int.negSucc 1) (Int.negSucc 1)],
  [r5 0 (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 2) (Int.negSucc 1), r5 1 (Int.negSucc 1) (Int.negSucc 1) (Int.negSucc 1) (Int.negSucc 1), r5 5 (Int.ofNat 2) (Int.negSucc 5) (Int.ofNat 2) (Int.negSucc 1), r5 6 (Int.negSucc 0) (Int.negSucc 0) (Int.negSucc 1) (Int.negSucc 1)],
  [r5 0 (Int.ofNat 2) (Int.negSucc 5) (Int.ofNat 2) (Int.negSucc 1), r5 1 (Int.negSucc 0) (Int.negSucc 0) (Int.negSucc 1) (Int.negSucc 1)],
  [r5 0 (Int.negSucc 3) (Int.negSucc 3) (Int.ofNat 4) (Int.ofNat 0), r5 5 (Int.negSucc 2) (Int.ofNat 5) (Int.ofNat 4) (Int.ofNat 0)],
  [r5 0 (Int.negSucc 2) (Int.ofNat 5) (Int.ofNat 4) (Int.ofNat 0)],
  [r5 0 (Int.ofNat 19) (Int.ofNat 3) (Int.ofNat 3) (Int.ofNat 1), r5 1 (Int.ofNat 16) (Int.ofNat 0) (Int.ofNat 2) (Int.negSucc 1), r5 2 (Int.ofNat 1) (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 1), r5 5 (Int.ofNat 8) (Int.ofNat 0) (Int.ofNat 3) (Int.ofNat 1), r5 6 (Int.ofNat 10) (Int.negSucc 5) (Int.ofNat 2) (Int.negSucc 1), r5 7 (Int.ofNat 2) (Int.ofNat 2) (Int.negSucc 0) (Int.ofNat 1)],
  [r5 0 (Int.ofNat 8) (Int.ofNat 0) (Int.ofNat 3) (Int.ofNat 1), r5 1 (Int.ofNat 10) (Int.negSucc 5) (Int.ofNat 2) (Int.negSucc 1), r5 2 (Int.ofNat 2) (Int.ofNat 2) (Int.negSucc 0) (Int.ofNat 1)],
  [r5 0 (Int.ofNat 8) (Int.ofNat 0) (Int.ofNat 1) (Int.negSucc 0), r5 1 (Int.ofNat 1) (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 1), r5 5 (Int.ofNat 5) (Int.negSucc 2) (Int.ofNat 1) (Int.negSucc 0), r5 6 (Int.ofNat 2) (Int.ofNat 2) (Int.negSucc 0) (Int.ofNat 1)]
]
def D4_ROWS_ARM_2 : List RowArm := [
  [r5 0 (Int.ofNat 5) (Int.negSucc 2) (Int.ofNat 1) (Int.negSucc 0), r5 1 (Int.ofNat 2) (Int.ofNat 2) (Int.negSucc 0) (Int.ofNat 1)],
  [r5 0 (Int.ofNat 1) (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 1), r5 5 (Int.ofNat 2) (Int.ofNat 2) (Int.negSucc 0) (Int.ofNat 1)],
  [r5 0 (Int.ofNat 2) (Int.ofNat 2) (Int.negSucc 0) (Int.ofNat 1)],
  [r5 0 (Int.negSucc 8) (Int.negSucc 0) (Int.ofNat 2) (Int.negSucc 1), r5 1 (Int.ofNat 8) (Int.ofNat 0) (Int.ofNat 2) (Int.ofNat 2), r5 2 (Int.ofNat 7) (Int.negSucc 0) (Int.negSucc 1) (Int.ofNat 2), r5 3 (Int.negSucc 1) (Int.negSucc 1) (Int.negSucc 1) (Int.negSucc 1), r5 5 (Int.negSucc 3) (Int.negSucc 3) (Int.ofNat 2) (Int.negSucc 1), r5 6 (Int.negSucc 0) (Int.ofNat 7) (Int.ofNat 2) (Int.ofNat 2), r5 7 (Int.ofNat 2) (Int.ofNat 2) (Int.negSucc 1) (Int.ofNat 2), r5 8 (Int.negSucc 0) (Int.negSucc 0) (Int.negSucc 1) (Int.negSucc 1)],
  [r5 0 (Int.negSucc 3) (Int.negSucc 3) (Int.ofNat 2) (Int.negSucc 1), r5 1 (Int.negSucc 0) (Int.ofNat 7) (Int.ofNat 2) (Int.ofNat 2), r5 2 (Int.ofNat 2) (Int.ofNat 2) (Int.negSucc 1) (Int.ofNat 2), r5 3 (Int.negSucc 0) (Int.negSucc 0) (Int.negSucc 1) (Int.negSucc 1)],
  [r5 0 (Int.ofNat 8) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0), r5 1 (Int.ofNat 2) (Int.ofNat 2) (Int.negSucc 1) (Int.ofNat 2), r5 2 (Int.negSucc 1) (Int.negSucc 1) (Int.negSucc 1) (Int.negSucc 1), r5 5 (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 0), r5 6 (Int.ofNat 0) (Int.ofNat 0) (Int.negSucc 1) (Int.ofNat 2), r5 7 (Int.negSucc 0) (Int.negSucc 0) (Int.negSucc 1) (Int.negSucc 1)],
  [r5 0 (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 0), r5 1 (Int.ofNat 0) (Int.ofNat 0) (Int.negSucc 1) (Int.ofNat 2), r5 2 (Int.negSucc 0) (Int.negSucc 0) (Int.negSucc 1) (Int.negSucc 1)],
  [r5 0 (Int.negSucc 2) (Int.ofNat 5) (Int.negSucc 1) (Int.ofNat 2), r5 1 (Int.negSucc 1) (Int.negSucc 1) (Int.negSucc 1) (Int.negSucc 1), r5 5 (Int.negSucc 1) (Int.negSucc 1) (Int.negSucc 1) (Int.ofNat 2), r5 6 (Int.negSucc 0) (Int.negSucc 0) (Int.negSucc 1) (Int.negSucc 1)],
  [r5 0 (Int.negSucc 1) (Int.negSucc 1) (Int.negSucc 1) (Int.ofNat 2), r5 1 (Int.negSucc 0) (Int.negSucc 0) (Int.negSucc 1) (Int.negSucc 1)],
  [r5 0 (Int.negSucc 7) (Int.ofNat 0) (Int.ofNat 2) (Int.ofNat 2), r5 1 (Int.ofNat 10) (Int.negSucc 5) (Int.ofNat 0) (Int.ofNat 0), r5 2 (Int.negSucc 1) (Int.negSucc 1) (Int.negSucc 1) (Int.negSucc 1), r5 5 (Int.negSucc 2) (Int.ofNat 5) (Int.ofNat 2) (Int.ofNat 2), r5 6 (Int.ofNat 4) (Int.ofNat 4) (Int.ofNat 0) (Int.ofNat 0), r5 7 (Int.negSucc 0) (Int.negSucc 0) (Int.negSucc 1) (Int.negSucc 1)],
  [r5 0 (Int.negSucc 2) (Int.ofNat 5) (Int.ofNat 2) (Int.ofNat 2), r5 1 (Int.ofNat 4) (Int.ofNat 4) (Int.ofNat 0) (Int.ofNat 0), r5 2 (Int.negSucc 0) (Int.negSucc 0) (Int.negSucc 1) (Int.negSucc 1)],
  [r5 0 (Int.ofNat 5) (Int.negSucc 2) (Int.ofNat 0) (Int.ofNat 0), r5 1 (Int.negSucc 1) (Int.negSucc 1) (Int.negSucc 1) (Int.negSucc 1), r5 5 (Int.ofNat 2) (Int.ofNat 2) (Int.ofNat 0) (Int.ofNat 0), r5 6 (Int.negSucc 0) (Int.negSucc 0) (Int.negSucc 1) (Int.negSucc 1)],
  [r5 0 (Int.ofNat 2) (Int.ofNat 2) (Int.ofNat 0) (Int.ofNat 0), r5 1 (Int.negSucc 0) (Int.negSucc 0) (Int.negSucc 1) (Int.negSucc 1)],
  [r5 0 (Int.negSucc 1) (Int.negSucc 1) (Int.negSucc 1) (Int.negSucc 1), r5 5 (Int.negSucc 0) (Int.negSucc 0) (Int.negSucc 1) (Int.negSucc 1)],
  [r5 0 (Int.negSucc 0) (Int.negSucc 0) (Int.negSucc 1) (Int.negSucc 1)],
  [r5 0 (Int.negSucc 21) (Int.ofNat 2) (Int.ofNat 2) (Int.ofNat 2), r5 1 (Int.negSucc 35) (Int.negSucc 3) (Int.ofNat 0) (Int.ofNat 0), r5 2 (Int.ofNat 8) (Int.negSucc 7) (Int.negSucc 3) (Int.negSucc 3), r5 3 (Int.ofNat 4) (Int.ofNat 4) (Int.ofNat 0) (Int.ofNat 0), r5 4 (Int.negSucc 1) (Int.ofNat 6) (Int.ofNat 2) (Int.ofNat 2), r5 5 (Int.ofNat 19) (Int.ofNat 3) (Int.ofNat 2) (Int.ofNat 2), r5 6 (Int.ofNat 32) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0), r5 7 (Int.ofNat 6) (Int.ofNat 6) (Int.negSucc 3) (Int.negSucc 3), r5 8 (Int.negSucc 7) (Int.negSucc 7) (Int.ofNat 0) (Int.ofNat 0), r5 9 (Int.negSucc 0) (Int.negSucc 0) (Int.ofNat 2) (Int.ofNat 2)],
  [r5 0 (Int.ofNat 19) (Int.ofNat 3) (Int.ofNat 2) (Int.ofNat 2), r5 1 (Int.ofNat 32) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0), r5 2 (Int.ofNat 6) (Int.ofNat 6) (Int.negSucc 3) (Int.negSucc 3), r5 3 (Int.negSucc 7) (Int.negSucc 7) (Int.ofNat 0) (Int.ofNat 0), r5 4 (Int.negSucc 0) (Int.negSucc 0) (Int.ofNat 2) (Int.ofNat 2)],
  [r5 0 (Int.negSucc 8) (Int.negSucc 0) (Int.ofNat 0) (Int.ofNat 0), r5 1 (Int.ofNat 4) (Int.negSucc 3) (Int.negSucc 1) (Int.negSucc 1), r5 2 (Int.ofNat 3) (Int.ofNat 3) (Int.ofNat 0) (Int.ofNat 0), r5 3 (Int.negSucc 1) (Int.ofNat 6) (Int.ofNat 2) (Int.ofNat 2), r5 5 (Int.ofNat 8) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0), r5 6 (Int.ofNat 3) (Int.ofNat 3) (Int.negSucc 1) (Int.negSucc 1), r5 7 (Int.negSucc 5) (Int.negSucc 5) (Int.ofNat 0) (Int.ofNat 0), r5 8 (Int.negSucc 0) (Int.negSucc 0) (Int.ofNat 2) (Int.ofNat 2)],
  [r5 0 (Int.ofNat 8) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0), r5 1 (Int.ofNat 3) (Int.ofNat 3) (Int.negSucc 1) (Int.negSucc 1), r5 2 (Int.negSucc 5) (Int.negSucc 5) (Int.ofNat 0) (Int.ofNat 0), r5 3 (Int.negSucc 0) (Int.negSucc 0) (Int.ofNat 2) (Int.ofNat 2)],
  [r5 0 (Int.ofNat 0) (Int.ofNat 0) (Int.negSucc 1) (Int.negSucc 1), r5 1 (Int.ofNat 2) (Int.ofNat 2) (Int.ofNat 0) (Int.ofNat 0), r5 2 (Int.negSucc 1) (Int.ofNat 6) (Int.ofNat 2) (Int.ofNat 2), r5 5 (Int.ofNat 5) (Int.negSucc 2) (Int.negSucc 1) (Int.negSucc 1), r5 6 (Int.negSucc 3) (Int.negSucc 3) (Int.ofNat 0) (Int.ofNat 0), r5 7 (Int.negSucc 0) (Int.negSucc 0) (Int.ofNat 2) (Int.ofNat 2)]
]
def D4_ROWS_ARM_3 : List RowArm := [
  [r5 0 (Int.ofNat 5) (Int.negSucc 2) (Int.negSucc 1) (Int.negSucc 1), r5 1 (Int.negSucc 3) (Int.negSucc 3) (Int.ofNat 0) (Int.ofNat 0), r5 2 (Int.negSucc 0) (Int.negSucc 0) (Int.ofNat 2) (Int.ofNat 2)],
  [r5 0 (Int.negSucc 3) (Int.negSucc 3) (Int.ofNat 2) (Int.negSucc 1), r5 1 (Int.ofNat 2) (Int.ofNat 2) (Int.ofNat 0) (Int.ofNat 0), r5 2 (Int.negSucc 1) (Int.ofNat 6) (Int.ofNat 2) (Int.ofNat 2), r5 5 (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 2) (Int.negSucc 1), r5 6 (Int.negSucc 3) (Int.negSucc 3) (Int.ofNat 0) (Int.ofNat 0), r5 7 (Int.negSucc 0) (Int.negSucc 0) (Int.ofNat 2) (Int.ofNat 2)],
  [r5 0 (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 2) (Int.negSucc 1), r5 1 (Int.negSucc 3) (Int.negSucc 3) (Int.ofNat 0) (Int.ofNat 0), r5 2 (Int.negSucc 0) (Int.negSucc 0) (Int.ofNat 2) (Int.ofNat 2)],
  [r5 0 (Int.ofNat 8) (Int.ofNat 0) (Int.negSucc 1) (Int.ofNat 2), r5 1 (Int.ofNat 2) (Int.ofNat 2) (Int.ofNat 0) (Int.ofNat 0), r5 2 (Int.negSucc 1) (Int.ofNat 6) (Int.ofNat 2) (Int.ofNat 2), r5 5 (Int.negSucc 2) (Int.ofNat 5) (Int.negSucc 1) (Int.ofNat 2), r5 6 (Int.negSucc 3) (Int.negSucc 3) (Int.ofNat 0) (Int.ofNat 0), r5 7 (Int.negSucc 0) (Int.negSucc 0) (Int.ofNat 2) (Int.ofNat 2)],
  [r5 0 (Int.negSucc 2) (Int.ofNat 5) (Int.negSucc 1) (Int.ofNat 2), r5 1 (Int.negSucc 3) (Int.negSucc 3) (Int.ofNat 0) (Int.ofNat 0), r5 2 (Int.negSucc 0) (Int.negSucc 0) (Int.ofNat 2) (Int.ofNat 2)],
  [r5 0 (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 0), r5 1 (Int.negSucc 1) (Int.ofNat 6) (Int.ofNat 2) (Int.ofNat 2), r5 5 (Int.negSucc 1) (Int.negSucc 1) (Int.ofNat 0) (Int.ofNat 0), r5 6 (Int.negSucc 0) (Int.negSucc 0) (Int.ofNat 2) (Int.ofNat 2)],
  [r5 0 (Int.negSucc 1) (Int.negSucc 1) (Int.ofNat 0) (Int.ofNat 0), r5 1 (Int.negSucc 0) (Int.negSucc 0) (Int.ofNat 2) (Int.ofNat 2)],
  [r5 0 (Int.negSucc 8) (Int.negSucc 0) (Int.ofNat 1) (Int.negSucc 0), r5 1 (Int.negSucc 15) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0), r5 2 (Int.ofNat 10) (Int.ofNat 2) (Int.negSucc 1) (Int.ofNat 2), r5 4 (Int.negSucc 0) (Int.negSucc 0) (Int.ofNat 1) (Int.negSucc 0), r5 5 (Int.ofNat 8) (Int.ofNat 0) (Int.ofNat 1) (Int.negSucc 0), r5 6 (Int.ofNat 12) (Int.negSucc 3) (Int.ofNat 0) (Int.ofNat 0), r5 7 (Int.ofNat 0) (Int.ofNat 8) (Int.negSucc 1) (Int.ofNat 2), r5 8 (Int.negSucc 3) (Int.negSucc 3) (Int.ofNat 0) (Int.ofNat 0), r5 9 (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 1) (Int.negSucc 0)],
  [r5 0 (Int.ofNat 8) (Int.ofNat 0) (Int.ofNat 1) (Int.negSucc 0), r5 1 (Int.ofNat 12) (Int.negSucc 3) (Int.ofNat 0) (Int.ofNat 0), r5 2 (Int.ofNat 0) (Int.ofNat 8) (Int.negSucc 1) (Int.ofNat 2), r5 3 (Int.negSucc 3) (Int.negSucc 3) (Int.ofNat 0) (Int.ofNat 0), r5 4 (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 1) (Int.negSucc 0)],
  [r5 0 (Int.negSucc 7) (Int.ofNat 0) (Int.ofNat 1) (Int.negSucc 0), r5 1 (Int.ofNat 3) (Int.ofNat 3) (Int.negSucc 0) (Int.ofNat 1), r5 2 (Int.ofNat 2) (Int.ofNat 2) (Int.negSucc 0) (Int.ofNat 1), r5 3 (Int.negSucc 0) (Int.negSucc 0) (Int.ofNat 1) (Int.negSucc 0), r5 5 (Int.ofNat 5) (Int.negSucc 2) (Int.ofNat 1) (Int.negSucc 0), r5 6 (Int.ofNat 2) (Int.ofNat 2) (Int.negSucc 0) (Int.ofNat 1), r5 7 (Int.negSucc 2) (Int.negSucc 2) (Int.negSucc 0) (Int.ofNat 1), r5 8 (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 1) (Int.negSucc 0)],
  [r5 0 (Int.ofNat 5) (Int.negSucc 2) (Int.ofNat 1) (Int.negSucc 0), r5 1 (Int.ofNat 2) (Int.ofNat 2) (Int.negSucc 0) (Int.ofNat 1), r5 2 (Int.negSucc 2) (Int.negSucc 2) (Int.negSucc 0) (Int.ofNat 1), r5 3 (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 1) (Int.negSucc 0)],
  [r5 0 (Int.ofNat 0) (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 1), r5 1 (Int.ofNat 7) (Int.negSucc 0) (Int.negSucc 0) (Int.ofNat 1), r5 2 (Int.negSucc 1) (Int.negSucc 1) (Int.ofNat 1) (Int.negSucc 0), r5 3 (Int.negSucc 0) (Int.negSucc 0) (Int.ofNat 1) (Int.negSucc 0), r5 5 (Int.ofNat 1) (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 1), r5 6 (Int.negSucc 1) (Int.ofNat 6) (Int.negSucc 0) (Int.ofNat 1), r5 7 (Int.negSucc 2) (Int.negSucc 2) (Int.ofNat 1) (Int.negSucc 0), r5 8 (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 1) (Int.negSucc 0)],
  [r5 0 (Int.ofNat 1) (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 1), r5 1 (Int.negSucc 1) (Int.ofNat 6) (Int.negSucc 0) (Int.ofNat 1), r5 2 (Int.negSucc 2) (Int.negSucc 2) (Int.ofNat 1) (Int.negSucc 0), r5 3 (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 1) (Int.negSucc 0)],
  [r5 0 (Int.ofNat 1) (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 1), r5 2 (Int.negSucc 0) (Int.negSucc 0) (Int.ofNat 1) (Int.negSucc 0), r5 5 (Int.ofNat 2) (Int.ofNat 2) (Int.negSucc 0) (Int.ofNat 1), r5 6 (Int.negSucc 1) (Int.negSucc 1) (Int.ofNat 0) (Int.ofNat 0), r5 7 (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 1) (Int.negSucc 0)],
  [r5 0 (Int.ofNat 2) (Int.ofNat 2) (Int.negSucc 0) (Int.ofNat 1), r5 1 (Int.negSucc 1) (Int.negSucc 1) (Int.ofNat 0) (Int.ofNat 0), r5 2 (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 1) (Int.negSucc 0)],
  [r5 0 (Int.negSucc 2) (Int.ofNat 5) (Int.ofNat 1) (Int.ofNat 3), r5 1 (Int.ofNat 4) (Int.ofNat 4) (Int.negSucc 1) (Int.ofNat 2), r5 2 (Int.negSucc 0) (Int.negSucc 0) (Int.ofNat 1) (Int.negSucc 0), r5 5 (Int.ofNat 2) (Int.ofNat 2) (Int.ofNat 1) (Int.ofNat 3), r5 6 (Int.negSucc 1) (Int.negSucc 1) (Int.negSucc 1) (Int.ofNat 2), r5 7 (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 1) (Int.negSucc 0)],
  [r5 0 (Int.ofNat 2) (Int.ofNat 2) (Int.ofNat 1) (Int.ofNat 3), r5 1 (Int.negSucc 1) (Int.negSucc 1) (Int.negSucc 1) (Int.ofNat 2), r5 2 (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 1) (Int.negSucc 0)],
  [r5 0 (Int.ofNat 5) (Int.negSucc 2) (Int.negSucc 0) (Int.negSucc 2), r5 2 (Int.negSucc 0) (Int.negSucc 0) (Int.ofNat 1) (Int.negSucc 0), r5 5 (Int.negSucc 1) (Int.negSucc 1) (Int.negSucc 0) (Int.negSucc 2), r5 6 (Int.negSucc 1) (Int.negSucc 1) (Int.ofNat 0) (Int.ofNat 0), r5 7 (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 1) (Int.negSucc 0)],
  [r5 0 (Int.negSucc 1) (Int.negSucc 1) (Int.negSucc 0) (Int.negSucc 2), r5 1 (Int.negSucc 1) (Int.negSucc 1) (Int.ofNat 0) (Int.ofNat 0), r5 2 (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 1) (Int.negSucc 0)],
  [r5 0 (Int.ofNat 2) (Int.ofNat 2) (Int.negSucc 0) (Int.ofNat 1), r5 1 (Int.negSucc 0) (Int.negSucc 0) (Int.ofNat 1) (Int.negSucc 0), r5 5 (Int.negSucc 0) (Int.negSucc 0) (Int.negSucc 0) (Int.ofNat 1), r5 6 (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 1) (Int.negSucc 0)]
]
def D4_ROWS_ARM_4 : List RowArm := [
  [r5 0 (Int.negSucc 0) (Int.negSucc 0) (Int.negSucc 0) (Int.ofNat 1), r5 1 (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 1) (Int.negSucc 0)],
  [r5 0 (Int.negSucc 1) (Int.ofNat 6) (Int.ofNat 2) (Int.ofNat 2), r5 5 (Int.negSucc 0) (Int.negSucc 0) (Int.ofNat 2) (Int.ofNat 2)],
  [r5 0 (Int.negSucc 0) (Int.negSucc 0) (Int.ofNat 2) (Int.ofNat 2)],
  [r5 0 (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 3), r5 1 (Int.negSucc 3) (Int.negSucc 3) (Int.ofNat 2) (Int.negSucc 1), r5 2 (Int.negSucc 0) (Int.negSucc 0) (Int.ofNat 1) (Int.negSucc 0), r5 5 (Int.negSucc 1) (Int.ofNat 6) (Int.ofNat 1) (Int.ofNat 3), r5 6 (Int.negSucc 1) (Int.negSucc 1) (Int.ofNat 2) (Int.negSucc 1), r5 7 (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 1) (Int.negSucc 0)],
  [r5 0 (Int.negSucc 1) (Int.ofNat 6) (Int.ofNat 1) (Int.ofNat 3), r5 1 (Int.negSucc 1) (Int.negSucc 1) (Int.ofNat 2) (Int.negSucc 1), r5 2 (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 1) (Int.negSucc 0)],
  [r5 0 (Int.negSucc 1) (Int.negSucc 1) (Int.ofNat 1) (Int.negSucc 0), r5 1 (Int.negSucc 0) (Int.negSucc 0) (Int.ofNat 1) (Int.negSucc 0), r5 5 (Int.negSucc 0) (Int.negSucc 0) (Int.ofNat 1) (Int.negSucc 0), r5 6 (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 1) (Int.negSucc 0)],
  [r5 0 (Int.negSucc 0) (Int.negSucc 0) (Int.ofNat 1) (Int.negSucc 0), r5 1 (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 1) (Int.negSucc 0)],
  [r5 0 (Int.negSucc 0) (Int.negSucc 0) (Int.ofNat 1) (Int.negSucc 0), r5 5 (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 1) (Int.negSucc 0)],
  [r5 0 (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 1) (Int.negSucc 0)],
  [r5 0 (Int.ofNat 4) (Int.ofNat 4) (Int.ofNat 0) (Int.ofNat 4), r5 1 (Int.ofNat 4) (Int.ofNat 4) (Int.ofNat 0) (Int.ofNat 0), r5 2 (Int.ofNat 12) (Int.negSucc 3) (Int.ofNat 0) (Int.negSucc 7), r5 3 (Int.negSucc 3) (Int.negSucc 3) (Int.ofNat 0) (Int.ofNat 0), r5 4 (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 4), r5 5 (Int.negSucc 2) (Int.ofNat 5) (Int.ofNat 0) (Int.ofNat 4), r5 6 (Int.negSucc 7) (Int.negSucc 7) (Int.ofNat 0) (Int.ofNat 0), r5 7 (Int.negSucc 5) (Int.negSucc 5) (Int.ofNat 0) (Int.negSucc 7), r5 9 (Int.ofNat 1) (Int.ofNat 9) (Int.ofNat 0) (Int.ofNat 4)],
  [r5 0 (Int.negSucc 2) (Int.ofNat 5) (Int.ofNat 0) (Int.ofNat 4), r5 1 (Int.negSucc 7) (Int.negSucc 7) (Int.ofNat 0) (Int.ofNat 0), r5 2 (Int.negSucc 5) (Int.negSucc 5) (Int.ofNat 0) (Int.negSucc 7), r5 4 (Int.ofNat 1) (Int.ofNat 9) (Int.ofNat 0) (Int.ofNat 4)],
  [r5 0 (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 0), r5 1 (Int.ofNat 6) (Int.negSucc 1) (Int.ofNat 0) (Int.negSucc 3), r5 2 (Int.negSucc 2) (Int.negSucc 2) (Int.ofNat 0) (Int.ofNat 0), r5 3 (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 4), r5 5 (Int.negSucc 1) (Int.negSucc 1) (Int.ofNat 0) (Int.ofNat 0), r5 6 (Int.negSucc 2) (Int.negSucc 2) (Int.ofNat 0) (Int.negSucc 3), r5 8 (Int.ofNat 1) (Int.ofNat 9) (Int.ofNat 0) (Int.ofNat 4)],
  [r5 0 (Int.negSucc 1) (Int.negSucc 1) (Int.ofNat 0) (Int.ofNat 0), r5 1 (Int.negSucc 2) (Int.negSucc 2) (Int.ofNat 0) (Int.negSucc 3), r5 3 (Int.ofNat 1) (Int.ofNat 9) (Int.ofNat 0) (Int.ofNat 4)],
  [r5 0 (Int.ofNat 2) (Int.negSucc 5) (Int.ofNat 0) (Int.negSucc 3), r5 1 (Int.negSucc 1) (Int.negSucc 1) (Int.ofNat 0) (Int.ofNat 0), r5 2 (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 4), r5 5 (Int.negSucc 0) (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 3), r5 7 (Int.ofNat 1) (Int.ofNat 9) (Int.ofNat 0) (Int.ofNat 4)],
  [r5 0 (Int.negSucc 0) (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 3), r5 2 (Int.ofNat 1) (Int.ofNat 9) (Int.ofNat 0) (Int.ofNat 4)],
  [r5 0 (Int.ofNat 2) (Int.ofNat 2) (Int.ofNat 0) (Int.ofNat 0), r5 1 (Int.negSucc 1) (Int.negSucc 1) (Int.ofNat 0) (Int.ofNat 0), r5 2 (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 4), r5 5 (Int.negSucc 0) (Int.negSucc 0) (Int.ofNat 0) (Int.ofNat 0), r5 7 (Int.ofNat 1) (Int.ofNat 9) (Int.ofNat 0) (Int.ofNat 4)],
  [r5 0 (Int.negSucc 0) (Int.negSucc 0) (Int.ofNat 0) (Int.ofNat 0), r5 2 (Int.ofNat 1) (Int.ofNat 9) (Int.ofNat 0) (Int.ofNat 4)],
  [r5 0 (Int.negSucc 0) (Int.negSucc 0) (Int.ofNat 0) (Int.ofNat 0), r5 1 (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 4), r5 6 (Int.ofNat 1) (Int.ofNat 9) (Int.ofNat 0) (Int.ofNat 4)],
  [r5 1 (Int.ofNat 1) (Int.ofNat 9) (Int.ofNat 0) (Int.ofNat 4)],
  [r5 0 (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 4), r5 5 (Int.ofNat 1) (Int.ofNat 9) (Int.ofNat 0) (Int.ofNat 4)]
]
def D4_ROWS_ARM_5 : List RowArm := [[r5 0 (Int.ofNat 1) (Int.ofNat 9) (Int.ofNat 0) (Int.ofNat 4)]]
def D4_ROWS_ARM : List RowArm := D4_ROWS_ARM_0 ++ D4_ROWS_ARM_1 ++ D4_ROWS_ARM_2 ++ D4_ROWS_ARM_3 ++ D4_ROWS_ARM_4 ++ D4_ROWS_ARM_5

def D4_U_LD : RowLD := [r3 1 (Int.ofNat 228) (Int.ofNat 4), r3 2 (Int.negSucc 43) (Int.ofNat 4), r3 3 (Int.negSucc 35) (Int.negSucc 3), r3 4 (Int.negSucc 3) (Int.negSucc 3), r3 5 (Int.ofNat 57) (Int.ofNat 1), r3 6 (Int.ofNat 88) (Int.negSucc 7), r3 7 (Int.ofNat 2) (Int.ofNat 2), r3 8 (Int.negSucc 31) (Int.ofNat 0), r3 9 (Int.negSucc 2) (Int.ofNat 5)]
def D4_P0_LD : RowLD := [r3 0 (Int.ofNat 57) (Int.ofNat 1), r3 1 (Int.ofNat 88) (Int.negSucc 7), r3 2 (Int.ofNat 2) (Int.ofNat 2), r3 3 (Int.negSucc 31) (Int.ofNat 0), r3 4 (Int.negSucc 2) (Int.ofNat 5)]
def D4_P1_LD : RowLD := [r3 0 (Int.ofNat 57) (Int.ofNat 1), r3 1 (Int.negSucc 21) (Int.ofNat 2), r3 2 (Int.negSucc 26) (Int.negSucc 2), r3 3 (Int.negSucc 3) (Int.negSucc 3), r3 5 (Int.ofNat 22) (Int.negSucc 1), r3 6 (Int.ofNat 1) (Int.ofNat 1), r3 7 (Int.negSucc 23) (Int.ofNat 0), r3 8 (Int.negSucc 2) (Int.ofNat 5)]
def D4_P4_LD : RowLD := [r3 0 (Int.ofNat 57) (Int.ofNat 1), r3 2 (Int.negSucc 25) (Int.negSucc 1), r3 3 (Int.ofNat 16) (Int.ofNat 0), r3 4 (Int.ofNat 1) (Int.ofNat 1), r3 5 (Int.negSucc 21) (Int.ofNat 2), r3 6 (Int.negSucc 35) (Int.negSucc 3), r3 7 (Int.negSucc 3) (Int.ofNat 4), r3 8 (Int.ofNat 12) (Int.negSucc 3), r3 9 (Int.ofNat 2) (Int.ofNat 2)]
def D4_ROWS_LD_0 : List RowLD := [
  [r3 0 (Int.ofNat 57) (Int.ofNat 1), r3 1 (Int.ofNat 88) (Int.negSucc 7), r3 2 (Int.ofNat 2) (Int.ofNat 2), r3 3 (Int.negSucc 31) (Int.ofNat 0), r3 4 (Int.negSucc 2) (Int.ofNat 5)],
  [r3 0 (Int.ofNat 57) (Int.ofNat 1), r3 1 (Int.negSucc 21) (Int.ofNat 2), r3 2 (Int.negSucc 26) (Int.negSucc 2), r3 3 (Int.negSucc 3) (Int.negSucc 3), r3 5 (Int.ofNat 22) (Int.negSucc 1), r3 6 (Int.ofNat 1) (Int.ofNat 1), r3 7 (Int.negSucc 23) (Int.ofNat 0), r3 8 (Int.negSucc 2) (Int.ofNat 5)],
  [r3 0 (Int.ofNat 22) (Int.negSucc 1), r3 1 (Int.ofNat 1) (Int.ofNat 1), r3 2 (Int.negSucc 23) (Int.ofNat 0), r3 3 (Int.negSucc 2) (Int.ofNat 5)],
  [r3 0 (Int.ofNat 22) (Int.negSucc 1), r3 1 (Int.negSucc 17) (Int.negSucc 1), r3 2 (Int.negSucc 3) (Int.negSucc 3), r3 5 (Int.ofNat 19) (Int.ofNat 3), r3 6 (Int.negSucc 15) (Int.ofNat 0), r3 7 (Int.negSucc 2) (Int.ofNat 5)],
  [r3 0 (Int.ofNat 19) (Int.ofNat 3), r3 1 (Int.negSucc 15) (Int.ofNat 0), r3 2 (Int.negSucc 2) (Int.ofNat 5)],
  [r3 0 (Int.negSucc 21) (Int.ofNat 2), r3 1 (Int.negSucc 17) (Int.negSucc 1), r3 2 (Int.negSucc 3) (Int.negSucc 3), r3 5 (Int.negSucc 8) (Int.negSucc 0), r3 6 (Int.negSucc 15) (Int.ofNat 0), r3 7 (Int.negSucc 2) (Int.ofNat 5)],
  [r3 0 (Int.negSucc 8) (Int.negSucc 0), r3 1 (Int.negSucc 15) (Int.ofNat 0), r3 2 (Int.negSucc 2) (Int.ofNat 5)],
  [r3 0 (Int.negSucc 8) (Int.negSucc 0), r3 1 (Int.negSucc 3) (Int.negSucc 3), r3 5 (Int.negSucc 7) (Int.ofNat 0), r3 6 (Int.negSucc 2) (Int.ofNat 5)],
  [r3 0 (Int.negSucc 7) (Int.ofNat 0), r3 1 (Int.negSucc 2) (Int.ofNat 5)],
  [r3 0 (Int.ofNat 57) (Int.ofNat 1), r3 2 (Int.negSucc 25) (Int.negSucc 1), r3 3 (Int.ofNat 16) (Int.ofNat 0), r3 4 (Int.ofNat 1) (Int.ofNat 1), r3 5 (Int.negSucc 21) (Int.ofNat 2), r3 6 (Int.negSucc 35) (Int.negSucc 3), r3 7 (Int.negSucc 3) (Int.ofNat 4), r3 8 (Int.ofNat 12) (Int.negSucc 3), r3 9 (Int.ofNat 2) (Int.ofNat 2)],
  [r3 0 (Int.negSucc 21) (Int.ofNat 2), r3 1 (Int.negSucc 35) (Int.negSucc 3), r3 2 (Int.negSucc 3) (Int.ofNat 4), r3 3 (Int.ofNat 12) (Int.negSucc 3), r3 4 (Int.ofNat 2) (Int.ofNat 2)],
  [r3 0 (Int.ofNat 22) (Int.negSucc 1), r3 1 (Int.negSucc 26) (Int.negSucc 2), r3 2 (Int.ofNat 8) (Int.ofNat 0), r3 3 (Int.ofNat 1) (Int.ofNat 1), r3 5 (Int.negSucc 8) (Int.negSucc 0), r3 6 (Int.negSucc 3) (Int.ofNat 4), r3 7 (Int.ofNat 7) (Int.negSucc 0), r3 8 (Int.ofNat 2) (Int.ofNat 2)],
  [r3 0 (Int.negSucc 8) (Int.negSucc 0), r3 1 (Int.negSucc 3) (Int.ofNat 4), r3 2 (Int.ofNat 7) (Int.negSucc 0), r3 3 (Int.ofNat 2) (Int.ofNat 2)],
  [r3 0 (Int.negSucc 21) (Int.ofNat 2), r3 1 (Int.ofNat 1) (Int.ofNat 1), r3 2 (Int.ofNat 16) (Int.ofNat 0), r3 3 (Int.ofNat 1) (Int.ofNat 1), r3 5 (Int.negSucc 8) (Int.negSucc 0), r3 7 (Int.ofNat 11) (Int.negSucc 4), r3 8 (Int.ofNat 2) (Int.ofNat 2)],
  [r3 0 (Int.negSucc 8) (Int.negSucc 0), r3 2 (Int.ofNat 11) (Int.negSucc 4), r3 3 (Int.ofNat 2) (Int.ofNat 2)],
  [r3 0 (Int.negSucc 8) (Int.negSucc 0), r3 1 (Int.ofNat 8) (Int.ofNat 0), r3 2 (Int.ofNat 1) (Int.ofNat 1), r3 5 (Int.negSucc 7) (Int.ofNat 0), r3 6 (Int.ofNat 6) (Int.negSucc 1), r3 7 (Int.ofNat 2) (Int.ofNat 2)],
  [r3 0 (Int.negSucc 7) (Int.ofNat 0), r3 1 (Int.ofNat 6) (Int.negSucc 1), r3 2 (Int.ofNat 2) (Int.ofNat 2)],
  [r3 0 (Int.negSucc 8) (Int.negSucc 0), r3 2 (Int.ofNat 1) (Int.ofNat 1), r3 5 (Int.ofNat 4) (Int.ofNat 4), r3 6 (Int.ofNat 2) (Int.ofNat 2), r3 7 (Int.ofNat 2) (Int.ofNat 2)],
  [r3 0 (Int.ofNat 4) (Int.ofNat 4), r3 1 (Int.ofNat 2) (Int.ofNat 2), r3 2 (Int.ofNat 2) (Int.ofNat 2)],
  [r3 0 (Int.negSucc 8) (Int.negSucc 0), r3 1 (Int.ofNat 8) (Int.ofNat 0), r3 2 (Int.ofNat 1) (Int.ofNat 1), r3 6 (Int.ofNat 6) (Int.negSucc 1), r3 7 (Int.ofNat 2) (Int.ofNat 2)]
]
def D4_ROWS_LD_1 : List RowLD := [
  [r3 1 (Int.ofNat 6) (Int.negSucc 1), r3 2 (Int.ofNat 2) (Int.ofNat 2)],
  [r3 1 (Int.ofNat 1) (Int.ofNat 1), r3 5 (Int.ofNat 1) (Int.ofNat 1), r3 6 (Int.ofNat 2) (Int.ofNat 2)],
  [r3 0 (Int.ofNat 1) (Int.ofNat 1), r3 1 (Int.ofNat 2) (Int.ofNat 2)],
  [r3 0 (Int.ofNat 22) (Int.negSucc 1), r3 1 (Int.negSucc 7) (Int.ofNat 0), r3 2 (Int.negSucc 3) (Int.ofNat 4), r3 3 (Int.ofNat 8) (Int.ofNat 0), r3 4 (Int.negSucc 1) (Int.negSucc 1), r3 5 (Int.negSucc 8) (Int.negSucc 0), r3 6 (Int.negSucc 11) (Int.negSucc 3), r3 7 (Int.ofNat 2) (Int.ofNat 10), r3 8 (Int.ofNat 4) (Int.negSucc 3), r3 9 (Int.negSucc 0) (Int.negSucc 0)],
  [r3 0 (Int.negSucc 8) (Int.negSucc 0), r3 1 (Int.negSucc 11) (Int.negSucc 3), r3 2 (Int.ofNat 2) (Int.ofNat 10), r3 3 (Int.ofNat 4) (Int.negSucc 3), r3 4 (Int.negSucc 0) (Int.negSucc 0)],
  [r3 0 (Int.negSucc 8) (Int.negSucc 0), r3 1 (Int.ofNat 4) (Int.ofNat 4), r3 2 (Int.ofNat 3) (Int.ofNat 3), r3 3 (Int.negSucc 1) (Int.negSucc 1), r3 6 (Int.ofNat 3) (Int.ofNat 3), r3 7 (Int.ofNat 2) (Int.negSucc 5), r3 8 (Int.negSucc 0) (Int.negSucc 0)],
  [r3 1 (Int.ofNat 3) (Int.ofNat 3), r3 2 (Int.ofNat 2) (Int.negSucc 5), r3 3 (Int.negSucc 0) (Int.negSucc 0)],
  [r3 0 (Int.ofNat 4) (Int.ofNat 4), r3 1 (Int.negSucc 1) (Int.ofNat 6), r3 2 (Int.negSucc 1) (Int.negSucc 1), r3 5 (Int.ofNat 1) (Int.ofNat 1), r3 6 (Int.ofNat 0) (Int.negSucc 7), r3 7 (Int.negSucc 0) (Int.negSucc 0)],
  [r3 0 (Int.ofNat 1) (Int.ofNat 1), r3 1 (Int.ofNat 0) (Int.negSucc 7), r3 2 (Int.negSucc 0) (Int.negSucc 0)],
  [r3 0 (Int.ofNat 19) (Int.ofNat 3), r3 1 (Int.negSucc 23) (Int.ofNat 0), r3 2 (Int.ofNat 11) (Int.negSucc 4), r3 3 (Int.negSucc 1) (Int.negSucc 1), r3 5 (Int.negSucc 7) (Int.ofNat 0), r3 6 (Int.negSucc 0) (Int.ofNat 7), r3 7 (Int.ofNat 6) (Int.negSucc 1), r3 8 (Int.negSucc 0) (Int.negSucc 0)],
  [r3 0 (Int.negSucc 7) (Int.ofNat 0), r3 1 (Int.negSucc 0) (Int.ofNat 7), r3 2 (Int.ofNat 6) (Int.negSucc 1), r3 3 (Int.negSucc 0) (Int.negSucc 0)],
  [r3 0 (Int.negSucc 7) (Int.ofNat 0), r3 1 (Int.ofNat 6) (Int.negSucc 1), r3 2 (Int.negSucc 1) (Int.negSucc 1), r3 5 (Int.ofNat 1) (Int.ofNat 1), r3 6 (Int.ofNat 4) (Int.negSucc 3), r3 7 (Int.negSucc 0) (Int.negSucc 0)],
  [r3 0 (Int.ofNat 1) (Int.ofNat 1), r3 1 (Int.ofNat 4) (Int.negSucc 3), r3 2 (Int.negSucc 0) (Int.negSucc 0)],
  [r3 0 (Int.ofNat 1) (Int.ofNat 1), r3 1 (Int.negSucc 1) (Int.negSucc 1), r3 5 (Int.ofNat 2) (Int.negSucc 5), r3 6 (Int.negSucc 0) (Int.negSucc 0)],
  [r3 0 (Int.ofNat 2) (Int.negSucc 5), r3 1 (Int.negSucc 0) (Int.negSucc 0)],
  [r3 0 (Int.negSucc 3) (Int.negSucc 3), r3 5 (Int.negSucc 2) (Int.ofNat 5)],
  [r3 0 (Int.negSucc 2) (Int.ofNat 5)],
  [r3 0 (Int.ofNat 19) (Int.ofNat 3), r3 1 (Int.ofNat 16) (Int.ofNat 0), r3 2 (Int.ofNat 1) (Int.ofNat 1), r3 5 (Int.ofNat 8) (Int.ofNat 0), r3 6 (Int.ofNat 10) (Int.negSucc 5), r3 7 (Int.ofNat 2) (Int.ofNat 2)],
  [r3 0 (Int.ofNat 8) (Int.ofNat 0), r3 1 (Int.ofNat 10) (Int.negSucc 5), r3 2 (Int.ofNat 2) (Int.ofNat 2)],
  [r3 0 (Int.ofNat 8) (Int.ofNat 0), r3 1 (Int.ofNat 1) (Int.ofNat 1), r3 5 (Int.ofNat 5) (Int.negSucc 2), r3 6 (Int.ofNat 2) (Int.ofNat 2)]
]
def D4_ROWS_LD_2 : List RowLD := [
  [r3 0 (Int.ofNat 5) (Int.negSucc 2), r3 1 (Int.ofNat 2) (Int.ofNat 2)],
  [r3 0 (Int.ofNat 1) (Int.ofNat 1), r3 5 (Int.ofNat 2) (Int.ofNat 2)],
  [r3 0 (Int.ofNat 2) (Int.ofNat 2)],
  [r3 0 (Int.negSucc 8) (Int.negSucc 0), r3 1 (Int.ofNat 8) (Int.ofNat 0), r3 2 (Int.ofNat 7) (Int.negSucc 0), r3 3 (Int.negSucc 1) (Int.negSucc 1), r3 5 (Int.negSucc 3) (Int.negSucc 3), r3 6 (Int.negSucc 0) (Int.ofNat 7), r3 7 (Int.ofNat 2) (Int.ofNat 2), r3 8 (Int.negSucc 0) (Int.negSucc 0)],
  [r3 0 (Int.negSucc 3) (Int.negSucc 3), r3 1 (Int.negSucc 0) (Int.ofNat 7), r3 2 (Int.ofNat 2) (Int.ofNat 2), r3 3 (Int.negSucc 0) (Int.negSucc 0)],
  [r3 0 (Int.ofNat 8) (Int.ofNat 0), r3 1 (Int.ofNat 2) (Int.ofNat 2), r3 2 (Int.negSucc 1) (Int.negSucc 1), r3 5 (Int.ofNat 1) (Int.ofNat 1), r3 7 (Int.negSucc 0) (Int.negSucc 0)],
  [r3 0 (Int.ofNat 1) (Int.ofNat 1), r3 2 (Int.negSucc 0) (Int.negSucc 0)],
  [r3 0 (Int.negSucc 2) (Int.ofNat 5), r3 1 (Int.negSucc 1) (Int.negSucc 1), r3 5 (Int.negSucc 1) (Int.negSucc 1), r3 6 (Int.negSucc 0) (Int.negSucc 0)],
  [r3 0 (Int.negSucc 1) (Int.negSucc 1), r3 1 (Int.negSucc 0) (Int.negSucc 0)],
  [r3 0 (Int.negSucc 7) (Int.ofNat 0), r3 1 (Int.ofNat 10) (Int.negSucc 5), r3 2 (Int.negSucc 1) (Int.negSucc 1), r3 5 (Int.negSucc 2) (Int.ofNat 5), r3 6 (Int.ofNat 4) (Int.ofNat 4), r3 7 (Int.negSucc 0) (Int.negSucc 0)],
  [r3 0 (Int.negSucc 2) (Int.ofNat 5), r3 1 (Int.ofNat 4) (Int.ofNat 4), r3 2 (Int.negSucc 0) (Int.negSucc 0)],
  [r3 0 (Int.ofNat 5) (Int.negSucc 2), r3 1 (Int.negSucc 1) (Int.negSucc 1), r3 5 (Int.ofNat 2) (Int.ofNat 2), r3 6 (Int.negSucc 0) (Int.negSucc 0)],
  [r3 0 (Int.ofNat 2) (Int.ofNat 2), r3 1 (Int.negSucc 0) (Int.negSucc 0)],
  [r3 0 (Int.negSucc 1) (Int.negSucc 1), r3 5 (Int.negSucc 0) (Int.negSucc 0)],
  [r3 0 (Int.negSucc 0) (Int.negSucc 0)],
  [r3 0 (Int.negSucc 21) (Int.ofNat 2), r3 1 (Int.negSucc 35) (Int.negSucc 3), r3 2 (Int.ofNat 8) (Int.negSucc 7), r3 3 (Int.ofNat 4) (Int.ofNat 4), r3 4 (Int.negSucc 1) (Int.ofNat 6), r3 5 (Int.ofNat 19) (Int.ofNat 3), r3 6 (Int.ofNat 32) (Int.ofNat 0), r3 7 (Int.ofNat 6) (Int.ofNat 6), r3 8 (Int.negSucc 7) (Int.negSucc 7), r3 9 (Int.negSucc 0) (Int.negSucc 0)],
  [r3 0 (Int.ofNat 19) (Int.ofNat 3), r3 1 (Int.ofNat 32) (Int.ofNat 0), r3 2 (Int.ofNat 6) (Int.ofNat 6), r3 3 (Int.negSucc 7) (Int.negSucc 7), r3 4 (Int.negSucc 0) (Int.negSucc 0)],
  [r3 0 (Int.negSucc 8) (Int.negSucc 0), r3 1 (Int.ofNat 4) (Int.negSucc 3), r3 2 (Int.ofNat 3) (Int.ofNat 3), r3 3 (Int.negSucc 1) (Int.ofNat 6), r3 5 (Int.ofNat 8) (Int.ofNat 0), r3 6 (Int.ofNat 3) (Int.ofNat 3), r3 7 (Int.negSucc 5) (Int.negSucc 5), r3 8 (Int.negSucc 0) (Int.negSucc 0)],
  [r3 0 (Int.ofNat 8) (Int.ofNat 0), r3 1 (Int.ofNat 3) (Int.ofNat 3), r3 2 (Int.negSucc 5) (Int.negSucc 5), r3 3 (Int.negSucc 0) (Int.negSucc 0)],
  [r3 1 (Int.ofNat 2) (Int.ofNat 2), r3 2 (Int.negSucc 1) (Int.ofNat 6), r3 5 (Int.ofNat 5) (Int.negSucc 2), r3 6 (Int.negSucc 3) (Int.negSucc 3), r3 7 (Int.negSucc 0) (Int.negSucc 0)]
]
def D4_ROWS_LD_3 : List RowLD := [
  [r3 0 (Int.ofNat 5) (Int.negSucc 2), r3 1 (Int.negSucc 3) (Int.negSucc 3), r3 2 (Int.negSucc 0) (Int.negSucc 0)],
  [r3 0 (Int.negSucc 3) (Int.negSucc 3), r3 1 (Int.ofNat 2) (Int.ofNat 2), r3 2 (Int.negSucc 1) (Int.ofNat 6), r3 5 (Int.ofNat 1) (Int.ofNat 1), r3 6 (Int.negSucc 3) (Int.negSucc 3), r3 7 (Int.negSucc 0) (Int.negSucc 0)],
  [r3 0 (Int.ofNat 1) (Int.ofNat 1), r3 1 (Int.negSucc 3) (Int.negSucc 3), r3 2 (Int.negSucc 0) (Int.negSucc 0)],
  [r3 0 (Int.ofNat 8) (Int.ofNat 0), r3 1 (Int.ofNat 2) (Int.ofNat 2), r3 2 (Int.negSucc 1) (Int.ofNat 6), r3 5 (Int.negSucc 2) (Int.ofNat 5), r3 6 (Int.negSucc 3) (Int.negSucc 3), r3 7 (Int.negSucc 0) (Int.negSucc 0)],
  [r3 0 (Int.negSucc 2) (Int.ofNat 5), r3 1 (Int.negSucc 3) (Int.negSucc 3), r3 2 (Int.negSucc 0) (Int.negSucc 0)],
  [r3 0 (Int.ofNat 1) (Int.ofNat 1), r3 1 (Int.negSucc 1) (Int.ofNat 6), r3 5 (Int.negSucc 1) (Int.negSucc 1), r3 6 (Int.negSucc 0) (Int.negSucc 0)],
  [r3 0 (Int.negSucc 1) (Int.negSucc 1), r3 1 (Int.negSucc 0) (Int.negSucc 0)],
  [r3 0 (Int.negSucc 8) (Int.negSucc 0), r3 1 (Int.negSucc 15) (Int.ofNat 0), r3 2 (Int.ofNat 10) (Int.ofNat 2), r3 4 (Int.negSucc 0) (Int.negSucc 0), r3 5 (Int.ofNat 8) (Int.ofNat 0), r3 6 (Int.ofNat 12) (Int.negSucc 3), r3 7 (Int.ofNat 0) (Int.ofNat 8), r3 8 (Int.negSucc 3) (Int.negSucc 3)],
  [r3 0 (Int.ofNat 8) (Int.ofNat 0), r3 1 (Int.ofNat 12) (Int.negSucc 3), r3 2 (Int.ofNat 0) (Int.ofNat 8), r3 3 (Int.negSucc 3) (Int.negSucc 3)],
  [r3 0 (Int.negSucc 7) (Int.ofNat 0), r3 1 (Int.ofNat 3) (Int.ofNat 3), r3 2 (Int.ofNat 2) (Int.ofNat 2), r3 3 (Int.negSucc 0) (Int.negSucc 0), r3 5 (Int.ofNat 5) (Int.negSucc 2), r3 6 (Int.ofNat 2) (Int.ofNat 2), r3 7 (Int.negSucc 2) (Int.negSucc 2)],
  [r3 0 (Int.ofNat 5) (Int.negSucc 2), r3 1 (Int.ofNat 2) (Int.ofNat 2), r3 2 (Int.negSucc 2) (Int.negSucc 2)],
  [r3 1 (Int.ofNat 7) (Int.negSucc 0), r3 2 (Int.negSucc 1) (Int.negSucc 1), r3 3 (Int.negSucc 0) (Int.negSucc 0), r3 5 (Int.ofNat 1) (Int.ofNat 1), r3 6 (Int.negSucc 1) (Int.ofNat 6), r3 7 (Int.negSucc 2) (Int.negSucc 2)],
  [r3 0 (Int.ofNat 1) (Int.ofNat 1), r3 1 (Int.negSucc 1) (Int.ofNat 6), r3 2 (Int.negSucc 2) (Int.negSucc 2)],
  [r3 0 (Int.ofNat 1) (Int.ofNat 1), r3 2 (Int.negSucc 0) (Int.negSucc 0), r3 5 (Int.ofNat 2) (Int.ofNat 2), r3 6 (Int.negSucc 1) (Int.negSucc 1)],
  [r3 0 (Int.ofNat 2) (Int.ofNat 2), r3 1 (Int.negSucc 1) (Int.negSucc 1)],
  [r3 0 (Int.negSucc 2) (Int.ofNat 5), r3 1 (Int.ofNat 4) (Int.ofNat 4), r3 2 (Int.negSucc 0) (Int.negSucc 0), r3 5 (Int.ofNat 2) (Int.ofNat 2), r3 6 (Int.negSucc 1) (Int.negSucc 1)],
  [r3 0 (Int.ofNat 2) (Int.ofNat 2), r3 1 (Int.negSucc 1) (Int.negSucc 1)],
  [r3 0 (Int.ofNat 5) (Int.negSucc 2), r3 2 (Int.negSucc 0) (Int.negSucc 0), r3 5 (Int.negSucc 1) (Int.negSucc 1), r3 6 (Int.negSucc 1) (Int.negSucc 1)],
  [r3 0 (Int.negSucc 1) (Int.negSucc 1), r3 1 (Int.negSucc 1) (Int.negSucc 1)],
  [r3 0 (Int.ofNat 2) (Int.ofNat 2), r3 1 (Int.negSucc 0) (Int.negSucc 0), r3 5 (Int.negSucc 0) (Int.negSucc 0)]
]
def D4_ROWS_LD_4 : List RowLD := [
  [r3 0 (Int.negSucc 0) (Int.negSucc 0)],
  [r3 0 (Int.negSucc 1) (Int.ofNat 6), r3 5 (Int.negSucc 0) (Int.negSucc 0)],
  [r3 0 (Int.negSucc 0) (Int.negSucc 0)],
  [r3 0 (Int.ofNat 1) (Int.ofNat 1), r3 1 (Int.negSucc 3) (Int.negSucc 3), r3 2 (Int.negSucc 0) (Int.negSucc 0), r3 5 (Int.negSucc 1) (Int.ofNat 6), r3 6 (Int.negSucc 1) (Int.negSucc 1)],
  [r3 0 (Int.negSucc 1) (Int.ofNat 6), r3 1 (Int.negSucc 1) (Int.negSucc 1)],
  [r3 0 (Int.negSucc 1) (Int.negSucc 1), r3 1 (Int.negSucc 0) (Int.negSucc 0), r3 5 (Int.negSucc 0) (Int.negSucc 0)],
  [r3 0 (Int.negSucc 0) (Int.negSucc 0)],
  [r3 0 (Int.negSucc 0) (Int.negSucc 0)],
  [],
  [r3 0 (Int.ofNat 4) (Int.ofNat 4), r3 1 (Int.ofNat 4) (Int.ofNat 4), r3 2 (Int.ofNat 12) (Int.negSucc 3), r3 3 (Int.negSucc 3) (Int.negSucc 3), r3 5 (Int.negSucc 2) (Int.ofNat 5), r3 6 (Int.negSucc 7) (Int.negSucc 7), r3 7 (Int.negSucc 5) (Int.negSucc 5), r3 9 (Int.ofNat 1) (Int.ofNat 9)],
  [r3 0 (Int.negSucc 2) (Int.ofNat 5), r3 1 (Int.negSucc 7) (Int.negSucc 7), r3 2 (Int.negSucc 5) (Int.negSucc 5), r3 4 (Int.ofNat 1) (Int.ofNat 9)],
  [r3 0 (Int.ofNat 1) (Int.ofNat 1), r3 1 (Int.ofNat 6) (Int.negSucc 1), r3 2 (Int.negSucc 2) (Int.negSucc 2), r3 5 (Int.negSucc 1) (Int.negSucc 1), r3 6 (Int.negSucc 2) (Int.negSucc 2), r3 8 (Int.ofNat 1) (Int.ofNat 9)],
  [r3 0 (Int.negSucc 1) (Int.negSucc 1), r3 1 (Int.negSucc 2) (Int.negSucc 2), r3 3 (Int.ofNat 1) (Int.ofNat 9)],
  [r3 0 (Int.ofNat 2) (Int.negSucc 5), r3 1 (Int.negSucc 1) (Int.negSucc 1), r3 5 (Int.negSucc 0) (Int.negSucc 0), r3 7 (Int.ofNat 1) (Int.ofNat 9)],
  [r3 0 (Int.negSucc 0) (Int.negSucc 0), r3 2 (Int.ofNat 1) (Int.ofNat 9)],
  [r3 0 (Int.ofNat 2) (Int.ofNat 2), r3 1 (Int.negSucc 1) (Int.negSucc 1), r3 5 (Int.negSucc 0) (Int.negSucc 0), r3 7 (Int.ofNat 1) (Int.ofNat 9)],
  [r3 0 (Int.negSucc 0) (Int.negSucc 0), r3 2 (Int.ofNat 1) (Int.ofNat 9)],
  [r3 0 (Int.negSucc 0) (Int.negSucc 0), r3 6 (Int.ofNat 1) (Int.ofNat 9)],
  [r3 1 (Int.ofNat 1) (Int.ofNat 9)],
  [r3 5 (Int.ofNat 1) (Int.ofNat 9)]
]
def D4_ROWS_LD_5 : List RowLD := [[r3 0 (Int.ofNat 1) (Int.ofNat 9)]]
def D4_ROWS_LD : List RowLD := D4_ROWS_LD_0 ++ D4_ROWS_LD_1 ++ D4_ROWS_LD_2 ++ D4_ROWS_LD_3 ++ D4_ROWS_LD_4 ++ D4_ROWS_LD_5

def Z_U_ROW : RowLD := []
def Z_P0_ROW : RowLD := [r3 0 (Int.ofNat 57) (Int.ofNat 1), r3 1 (Int.ofNat 176) (Int.negSucc 15), r3 2 (Int.ofNat 148) (Int.ofNat 20), r3 3 (Int.negSucc 31) (Int.negSucc 31), r3 4 (Int.negSucc 81) (Int.ofNat 94), r3 5 (Int.negSucc 15) (Int.negSucc 79), r3 6 (Int.ofNat 4) (Int.ofNat 4), r3 8 (Int.ofNat 1) (Int.ofNat 9)]
def Z_P1_ROW : RowLD := [r3 0 (Int.ofNat 57) (Int.ofNat 1), r3 1 (Int.negSucc 21) (Int.ofNat 2), r3 2 (Int.negSucc 0) (Int.negSucc 0), r3 3 (Int.negSucc 35) (Int.negSucc 3), r3 4 (Int.ofNat 7) (Int.negSucc 0), r3 5 (Int.negSucc 5) (Int.ofNat 2), r3 6 (Int.ofNat 1) (Int.ofNat 1)]
def Z_P4_ROW : RowLD := [r3 0 (Int.ofNat 57) (Int.ofNat 1), r3 1 (Int.negSucc 21) (Int.ofNat 2), r3 2 (Int.negSucc 0) (Int.negSucc 0), r3 3 (Int.negSucc 35) (Int.negSucc 3), r3 4 (Int.ofNat 7) (Int.negSucc 0), r3 5 (Int.negSucc 5) (Int.ofNat 2), r3 6 (Int.ofNat 1) (Int.ofNat 1)]
def Z_ROWS_0 : List RowLD := [
  [r3 0 (Int.ofNat 57) (Int.ofNat 1), r3 1 (Int.ofNat 176) (Int.negSucc 15), r3 2 (Int.ofNat 148) (Int.ofNat 20), r3 3 (Int.negSucc 31) (Int.negSucc 31), r3 4 (Int.negSucc 81) (Int.ofNat 94), r3 5 (Int.negSucc 15) (Int.negSucc 79), r3 6 (Int.ofNat 4) (Int.ofNat 4), r3 8 (Int.ofNat 1) (Int.ofNat 9)],
  [r3 0 (Int.ofNat 57) (Int.ofNat 1), r3 1 (Int.negSucc 21) (Int.ofNat 2), r3 2 (Int.negSucc 0) (Int.negSucc 0), r3 3 (Int.negSucc 35) (Int.negSucc 3), r3 4 (Int.ofNat 7) (Int.negSucc 0), r3 5 (Int.negSucc 5) (Int.ofNat 2), r3 6 (Int.ofNat 1) (Int.ofNat 1)],
  [r3 0 (Int.ofNat 22) (Int.negSucc 1), r3 1 (Int.ofNat 37) (Int.ofNat 5), r3 2 (Int.negSucc 11) (Int.negSucc 11), r3 3 (Int.negSucc 40) (Int.ofNat 47), r3 4 (Int.negSucc 9) (Int.negSucc 49), r3 5 (Int.ofNat 3) (Int.ofNat 3), r3 7 (Int.ofNat 1) (Int.ofNat 9)],
  [r3 0 (Int.ofNat 22) (Int.negSucc 1), r3 1 (Int.ofNat 18) (Int.ofNat 2), r3 2 (Int.negSucc 43) (Int.ofNat 4), r3 3 (Int.ofNat 12) (Int.negSucc 3), r3 4 (Int.negSucc 9) (Int.negSucc 1), r3 5 (Int.ofNat 2) (Int.ofNat 2)],
  [r3 0 (Int.ofNat 19) (Int.ofNat 3), r3 1 (Int.ofNat 16) (Int.ofNat 0), r3 2 (Int.negSucc 20) (Int.ofNat 19), r3 3 (Int.negSucc 15) (Int.negSucc 31), r3 4 (Int.ofNat 1) (Int.ofNat 1), r3 6 (Int.ofNat 1) (Int.ofNat 9)],
  [r3 0 (Int.negSucc 21) (Int.ofNat 2), r3 1 (Int.negSucc 9) (Int.negSucc 1), r3 2 (Int.negSucc 31) (Int.negSucc 7), r3 3 (Int.ofNat 8) (Int.ofNat 0), r3 4 (Int.negSucc 9) (Int.ofNat 6), r3 5 (Int.ofNat 2) (Int.ofNat 2)],
  [r3 0 (Int.negSucc 8) (Int.negSucc 0), r3 1 (Int.negSucc 27) (Int.negSucc 3), r3 2 (Int.negSucc 24) (Int.ofNat 23), r3 3 (Int.negSucc 3) (Int.negSucc 27), r3 4 (Int.ofNat 1) (Int.ofNat 1), r3 6 (Int.ofNat 1) (Int.ofNat 9)],
  [r3 0 (Int.negSucc 8) (Int.negSucc 0), r3 1 (Int.negSucc 19) (Int.negSucc 3), r3 2 (Int.ofNat 6) (Int.negSucc 1), r3 3 (Int.negSucc 11) (Int.ofNat 4), r3 4 (Int.ofNat 3) (Int.ofNat 3)],
  [r3 0 (Int.negSucc 7) (Int.ofNat 0), r3 1 (Int.negSucc 14) (Int.ofNat 9), r3 2 (Int.negSucc 7) (Int.negSucc 15), r3 3 (Int.negSucc 1) (Int.negSucc 1), r3 5 (Int.ofNat 1) (Int.ofNat 9)],
  [r3 0 (Int.ofNat 57) (Int.ofNat 1), r3 1 (Int.negSucc 21) (Int.ofNat 2), r3 2 (Int.negSucc 0) (Int.negSucc 0), r3 3 (Int.negSucc 35) (Int.negSucc 3), r3 4 (Int.ofNat 7) (Int.negSucc 0), r3 5 (Int.negSucc 5) (Int.ofNat 2), r3 6 (Int.ofNat 1) (Int.ofNat 1)],
  [r3 0 (Int.negSucc 21) (Int.ofNat 2), r3 1 (Int.negSucc 36) (Int.negSucc 4), r3 2 (Int.ofNat 12) (Int.ofNat 12), r3 3 (Int.ofNat 41) (Int.negSucc 46), r3 4 (Int.ofNat 10) (Int.ofNat 50), r3 5 (Int.negSucc 2) (Int.negSucc 2), r3 7 (Int.negSucc 0) (Int.negSucc 8)],
  [r3 0 (Int.ofNat 22) (Int.negSucc 1), r3 1 (Int.negSucc 27) (Int.negSucc 3), r3 2 (Int.ofNat 8) (Int.ofNat 0), r3 3 (Int.negSucc 3) (Int.ofNat 4), r3 4 (Int.ofNat 2) (Int.ofNat 2)],
  [r3 0 (Int.negSucc 8) (Int.negSucc 0), r3 1 (Int.negSucc 3) (Int.ofNat 4), r3 2 (Int.ofNat 13) (Int.negSucc 18), r3 3 (Int.ofNat 4) (Int.ofNat 28), r3 4 (Int.negSucc 2) (Int.negSucc 2), r3 6 (Int.negSucc 0) (Int.negSucc 8)],
  [r3 0 (Int.negSucc 21) (Int.ofNat 2), r3 1 (Int.ofNat 28) (Int.ofNat 4), r3 2 (Int.negSucc 7) (Int.ofNat 0), r3 3 (Int.ofNat 4) (Int.negSucc 3), r3 4 (Int.negSucc 1) (Int.negSucc 1)],
  [r3 0 (Int.negSucc 8) (Int.negSucc 0), r3 1 (Int.negSucc 3) (Int.ofNat 4), r3 2 (Int.ofNat 13) (Int.negSucc 18), r3 3 (Int.ofNat 4) (Int.ofNat 28), r3 4 (Int.negSucc 2) (Int.negSucc 2), r3 6 (Int.negSucc 0) (Int.negSucc 8)],
  [r3 0 (Int.negSucc 8) (Int.negSucc 0), r3 1 (Int.ofNat 12) (Int.negSucc 3), r3 2 (Int.negSucc 5) (Int.ofNat 2), r3 3 (Int.ofNat 4) (Int.ofNat 4), r3 4 (Int.negSucc 0) (Int.negSucc 0)],
  [r3 0 (Int.negSucc 7) (Int.ofNat 0), r3 1 (Int.ofNat 3) (Int.negSucc 4), r3 2 (Int.ofNat 8) (Int.ofNat 16), r3 3 (Int.negSucc 1) (Int.negSucc 1), r3 5 (Int.negSucc 0) (Int.negSucc 8)],
  [r3 0 (Int.negSucc 8) (Int.negSucc 0), r3 1 (Int.ofNat 8) (Int.ofNat 0), r3 2 (Int.negSucc 5) (Int.ofNat 2), r3 3 (Int.ofNat 8) (Int.ofNat 0), r3 4 (Int.negSucc 0) (Int.negSucc 0)],
  [r3 0 (Int.ofNat 4) (Int.ofNat 4), r3 1 (Int.ofNat 3) (Int.negSucc 4), r3 2 (Int.negSucc 3) (Int.ofNat 12), r3 3 (Int.negSucc 1) (Int.negSucc 1), r3 5 (Int.negSucc 0) (Int.negSucc 8)],
  [r3 0 (Int.negSucc 8) (Int.negSucc 0), r3 1 (Int.ofNat 12) (Int.ofNat 4), r3 2 (Int.negSucc 5) (Int.ofNat 2), r3 3 (Int.ofNat 4) (Int.negSucc 3), r3 4 (Int.negSucc 0) (Int.negSucc 0)]
]
def Z_ROWS_1 : List RowLD := [
  [r3 1 (Int.ofNat 3) (Int.negSucc 4), r3 2 (Int.ofNat 0) (Int.ofNat 16), r3 3 (Int.negSucc 1) (Int.negSucc 1), r3 5 (Int.negSucc 0) (Int.negSucc 8)],
  [r3 1 (Int.negSucc 5) (Int.ofNat 2), r3 2 (Int.ofNat 8) (Int.ofNat 0), r3 3 (Int.negSucc 1) (Int.negSucc 1)],
  [r3 0 (Int.ofNat 1) (Int.ofNat 1), r3 1 (Int.ofNat 0) (Int.ofNat 8), r3 4 (Int.negSucc 0) (Int.negSucc 8)],
  [r3 0 (Int.ofNat 22) (Int.negSucc 1), r3 1 (Int.ofNat 10) (Int.ofNat 2), r3 2 (Int.ofNat 32) (Int.ofNat 8), r3 3 (Int.negSucc 7) (Int.ofNat 0), r3 4 (Int.ofNat 10) (Int.negSucc 5), r3 5 (Int.negSucc 1) (Int.negSucc 1)],
  [r3 0 (Int.negSucc 8) (Int.negSucc 0), r3 1 (Int.negSucc 27) (Int.negSucc 3), r3 2 (Int.negSucc 24) (Int.ofNat 23), r3 3 (Int.negSucc 3) (Int.negSucc 27), r3 4 (Int.ofNat 1) (Int.ofNat 1), r3 6 (Int.ofNat 1) (Int.ofNat 9)],
  [r3 0 (Int.negSucc 8) (Int.negSucc 0), r3 1 (Int.ofNat 12) (Int.ofNat 4), r3 2 (Int.negSucc 5) (Int.ofNat 2), r3 3 (Int.ofNat 4) (Int.negSucc 3), r3 4 (Int.negSucc 0) (Int.negSucc 0)],
  [r3 1 (Int.negSucc 2) (Int.ofNat 5), r3 2 (Int.ofNat 0) (Int.negSucc 15), r3 3 (Int.ofNat 2) (Int.ofNat 2), r3 5 (Int.ofNat 1) (Int.ofNat 9)],
  [r3 0 (Int.ofNat 4) (Int.ofNat 4), r3 1 (Int.negSucc 3) (Int.ofNat 4), r3 2 (Int.ofNat 0) (Int.negSucc 7)],
  [r3 0 (Int.ofNat 1) (Int.ofNat 1), r3 1 (Int.negSucc 3) (Int.negSucc 11), r3 2 (Int.ofNat 2) (Int.ofNat 2), r3 4 (Int.ofNat 1) (Int.ofNat 9)],
  [r3 0 (Int.ofNat 19) (Int.ofNat 3), r3 1 (Int.negSucc 7) (Int.ofNat 0), r3 2 (Int.ofNat 6) (Int.negSucc 9), r3 3 (Int.ofNat 0) (Int.negSucc 7), r3 4 (Int.negSucc 0) (Int.negSucc 0)],
  [r3 0 (Int.negSucc 7) (Int.ofNat 0), r3 1 (Int.negSucc 10) (Int.ofNat 13), r3 2 (Int.ofNat 0) (Int.negSucc 7), r3 3 (Int.ofNat 2) (Int.ofNat 2), r3 5 (Int.ofNat 1) (Int.ofNat 9)],
  [r3 0 (Int.negSucc 7) (Int.ofNat 0), r3 1 (Int.ofNat 4) (Int.negSucc 3), r3 2 (Int.negSucc 3) (Int.negSucc 3)],
  [r3 0 (Int.ofNat 1) (Int.ofNat 1), r3 1 (Int.ofNat 4) (Int.negSucc 3), r3 2 (Int.ofNat 2) (Int.ofNat 2), r3 4 (Int.ofNat 1) (Int.ofNat 9)],
  [r3 0 (Int.ofNat 1) (Int.ofNat 1), r3 1 (Int.negSucc 5) (Int.negSucc 5), r3 2 (Int.ofNat 1) (Int.ofNat 1)],
  [r3 0 (Int.ofNat 2) (Int.negSucc 5), r3 1 (Int.ofNat 1) (Int.ofNat 1), r3 3 (Int.ofNat 1) (Int.ofNat 9)],
  [r3 0 (Int.negSucc 3) (Int.negSucc 3), r3 1 (Int.negSucc 3) (Int.negSucc 3), r3 2 (Int.negSucc 11) (Int.ofNat 4), r3 3 (Int.ofNat 4) (Int.ofNat 4)],
  [r3 0 (Int.negSucc 2) (Int.ofNat 5), r3 1 (Int.negSucc 7) (Int.negSucc 7), r3 2 (Int.negSucc 5) (Int.negSucc 5), r3 4 (Int.ofNat 1) (Int.ofNat 9)],
  [r3 0 (Int.ofNat 19) (Int.ofNat 3), r3 1 (Int.negSucc 7) (Int.ofNat 0), r3 2 (Int.ofNat 6) (Int.negSucc 9), r3 3 (Int.ofNat 0) (Int.negSucc 7), r3 4 (Int.negSucc 0) (Int.negSucc 0)],
  [r3 0 (Int.ofNat 8) (Int.ofNat 0), r3 1 (Int.ofNat 11) (Int.negSucc 12), r3 2 (Int.ofNat 0) (Int.ofNat 8), r3 3 (Int.negSucc 1) (Int.negSucc 1), r3 5 (Int.negSucc 0) (Int.negSucc 8)],
  [r3 0 (Int.ofNat 8) (Int.ofNat 0), r3 1 (Int.negSucc 1) (Int.negSucc 1), r3 2 (Int.ofNat 4) (Int.negSucc 3), r3 3 (Int.negSucc 1) (Int.negSucc 1)]
]
def Z_ROWS_2 : List RowLD := [
  [r3 0 (Int.ofNat 5) (Int.negSucc 2), r3 1 (Int.ofNat 4) (Int.ofNat 4), r3 4 (Int.negSucc 0) (Int.negSucc 8)],
  [r3 0 (Int.ofNat 1) (Int.ofNat 1), r3 1 (Int.ofNat 6) (Int.negSucc 1), r3 2 (Int.negSucc 2) (Int.negSucc 2)],
  [r3 0 (Int.ofNat 2) (Int.ofNat 2), r3 1 (Int.ofNat 3) (Int.ofNat 3), r3 3 (Int.negSucc 0) (Int.negSucc 8)],
  [r3 0 (Int.negSucc 8) (Int.negSucc 0), r3 1 (Int.ofNat 8) (Int.ofNat 0), r3 2 (Int.negSucc 5) (Int.ofNat 2), r3 3 (Int.ofNat 8) (Int.ofNat 0), r3 4 (Int.negSucc 0) (Int.negSucc 0)],
  [r3 0 (Int.negSucc 3) (Int.negSucc 3), r3 1 (Int.negSucc 2) (Int.ofNat 5), r3 2 (Int.ofNat 4) (Int.negSucc 11), r3 3 (Int.ofNat 2) (Int.ofNat 2), r3 5 (Int.ofNat 1) (Int.ofNat 9)],
  [r3 0 (Int.ofNat 8) (Int.ofNat 0), r3 1 (Int.negSucc 3) (Int.ofNat 4), r3 2 (Int.ofNat 4) (Int.ofNat 4)],
  [r3 0 (Int.ofNat 1) (Int.ofNat 1), r3 1 (Int.ofNat 4) (Int.negSucc 3), r3 2 (Int.ofNat 2) (Int.ofNat 2), r3 4 (Int.ofNat 1) (Int.ofNat 9)],
  [r3 0 (Int.negSucc 2) (Int.ofNat 5), r3 1 (Int.ofNat 2) (Int.ofNat 2), r3 2 (Int.ofNat 1) (Int.ofNat 1)],
  [r3 0 (Int.negSucc 1) (Int.negSucc 1), r3 1 (Int.ofNat 1) (Int.ofNat 1), r3 3 (Int.ofNat 1) (Int.ofNat 9)],
  [r3 0 (Int.negSucc 7) (Int.ofNat 0), r3 1 (Int.ofNat 8) (Int.negSucc 7), r3 2 (Int.ofNat 0) (Int.negSucc 7)],
  [r3 0 (Int.negSucc 2) (Int.ofNat 5), r3 2 (Int.ofNat 2) (Int.ofNat 2), r3 4 (Int.ofNat 1) (Int.ofNat 9)],
  [r3 0 (Int.ofNat 5) (Int.negSucc 2), r3 1 (Int.negSucc 1) (Int.negSucc 1), r3 2 (Int.ofNat 1) (Int.ofNat 1)],
  [r3 0 (Int.ofNat 2) (Int.ofNat 2), r3 1 (Int.ofNat 1) (Int.ofNat 1), r3 3 (Int.ofNat 1) (Int.ofNat 9)],
  [r3 0 (Int.negSucc 1) (Int.negSucc 1), r3 1 (Int.ofNat 2) (Int.ofNat 2)],
  [r3 0 (Int.negSucc 0) (Int.negSucc 0), r3 2 (Int.ofNat 1) (Int.ofNat 9)],
  [r3 0 (Int.negSucc 21) (Int.ofNat 2), r3 1 (Int.negSucc 17) (Int.negSucc 1), r3 2 (Int.ofNat 44) (Int.negSucc 3), r3 3 (Int.negSucc 11) (Int.ofNat 4), r3 4 (Int.ofNat 10) (Int.ofNat 2), r3 5 (Int.negSucc 1) (Int.negSucc 1)],
  [r3 0 (Int.ofNat 19) (Int.ofNat 3), r3 1 (Int.ofNat 16) (Int.ofNat 0), r3 2 (Int.negSucc 20) (Int.ofNat 19), r3 3 (Int.negSucc 15) (Int.negSucc 31), r3 4 (Int.ofNat 1) (Int.ofNat 1), r3 6 (Int.ofNat 1) (Int.ofNat 9)],
  [r3 0 (Int.negSucc 8) (Int.negSucc 0), r3 1 (Int.ofNat 12) (Int.negSucc 3), r3 2 (Int.negSucc 5) (Int.ofNat 2), r3 3 (Int.ofNat 4) (Int.ofNat 4), r3 4 (Int.negSucc 0) (Int.negSucc 0)],
  [r3 0 (Int.ofNat 8) (Int.ofNat 0), r3 1 (Int.negSucc 2) (Int.ofNat 5), r3 2 (Int.negSucc 7) (Int.negSucc 15), r3 3 (Int.ofNat 2) (Int.ofNat 2), r3 5 (Int.ofNat 1) (Int.ofNat 9)],
  []
]
def Z_ROWS_3 : List RowLD := [
  [r3 0 (Int.ofNat 5) (Int.negSucc 2), r3 1 (Int.negSucc 7) (Int.negSucc 7), r3 2 (Int.ofNat 2) (Int.ofNat 2), r3 4 (Int.ofNat 1) (Int.ofNat 9)],
  [r3 0 (Int.negSucc 3) (Int.negSucc 3), r3 1 (Int.ofNat 4) (Int.negSucc 3), r3 2 (Int.ofNat 0) (Int.ofNat 8)],
  [r3 0 (Int.ofNat 1) (Int.ofNat 1), r3 1 (Int.negSucc 3) (Int.negSucc 11), r3 2 (Int.ofNat 2) (Int.ofNat 2), r3 4 (Int.ofNat 1) (Int.ofNat 9)],
  [r3 0 (Int.ofNat 8) (Int.ofNat 0), r3 1 (Int.negSucc 7) (Int.ofNat 8), r3 2 (Int.ofNat 0) (Int.ofNat 8)],
  [r3 0 (Int.negSucc 2) (Int.ofNat 5), r3 2 (Int.ofNat 2) (Int.ofNat 2), r3 4 (Int.ofNat 1) (Int.ofNat 9)],
  [r3 0 (Int.ofNat 1) (Int.ofNat 1), r3 1 (Int.negSucc 1) (Int.ofNat 6), r3 2 (Int.ofNat 1) (Int.ofNat 1)],
  [r3 0 (Int.negSucc 1) (Int.negSucc 1), r3 1 (Int.ofNat 1) (Int.ofNat 1), r3 3 (Int.ofNat 1) (Int.ofNat 9)],
  [r3 0 (Int.negSucc 8) (Int.negSucc 0), r3 1 (Int.negSucc 19) (Int.negSucc 3), r3 2 (Int.ofNat 6) (Int.negSucc 1), r3 3 (Int.negSucc 11) (Int.ofNat 4), r3 4 (Int.ofNat 3) (Int.ofNat 3)],
  [r3 0 (Int.ofNat 8) (Int.ofNat 0), r3 1 (Int.ofNat 15) (Int.negSucc 8), r3 2 (Int.ofNat 8) (Int.ofNat 16), r3 3 (Int.ofNat 2) (Int.ofNat 2), r3 5 (Int.negSucc 0) (Int.negSucc 8)],
  [r3 0 (Int.negSucc 7) (Int.ofNat 0), r3 1 (Int.ofNat 2) (Int.ofNat 2), r3 2 (Int.negSucc 3) (Int.ofNat 4), r3 3 (Int.ofNat 2) (Int.ofNat 2)],
  [r3 0 (Int.ofNat 5) (Int.negSucc 2), r3 1 (Int.ofNat 4) (Int.ofNat 4), r3 4 (Int.negSucc 0) (Int.negSucc 8)],
  [r3 1 (Int.ofNat 6) (Int.negSucc 1), r3 2 (Int.negSucc 7) (Int.ofNat 0), r3 3 (Int.ofNat 2) (Int.ofNat 2)],
  [r3 0 (Int.ofNat 1) (Int.ofNat 1), r3 1 (Int.ofNat 0) (Int.ofNat 8), r3 4 (Int.negSucc 0) (Int.negSucc 8)],
  [r3 0 (Int.ofNat 1) (Int.ofNat 1), r3 1 (Int.negSucc 1) (Int.ofNat 6), r3 2 (Int.ofNat 1) (Int.ofNat 1)],
  [r3 0 (Int.ofNat 2) (Int.ofNat 2), r3 1 (Int.negSucc 0) (Int.negSucc 0), r3 3 (Int.negSucc 0) (Int.negSucc 8)],
  [r3 0 (Int.negSucc 2) (Int.ofNat 5), r3 1 (Int.ofNat 2) (Int.ofNat 2), r3 2 (Int.ofNat 1) (Int.ofNat 1)],
  [r3 0 (Int.ofNat 2) (Int.ofNat 2), r3 1 (Int.negSucc 0) (Int.negSucc 0), r3 3 (Int.negSucc 0) (Int.negSucc 8)],
  [r3 0 (Int.ofNat 5) (Int.negSucc 2), r3 1 (Int.negSucc 1) (Int.negSucc 1), r3 2 (Int.ofNat 1) (Int.ofNat 1)],
  [r3 0 (Int.negSucc 1) (Int.negSucc 1), r3 1 (Int.negSucc 0) (Int.negSucc 0), r3 3 (Int.negSucc 0) (Int.negSucc 8)],
  [r3 0 (Int.ofNat 2) (Int.ofNat 2)]
]
def Z_ROWS_4 : List RowLD := [
  [r3 0 (Int.negSucc 0) (Int.negSucc 0), r3 2 (Int.negSucc 0) (Int.negSucc 8)],
  [r3 0 (Int.negSucc 1) (Int.ofNat 6), r3 1 (Int.ofNat 2) (Int.ofNat 2)],
  [r3 0 (Int.negSucc 0) (Int.negSucc 0), r3 2 (Int.ofNat 1) (Int.ofNat 9)],
  [r3 0 (Int.ofNat 1) (Int.ofNat 1), r3 1 (Int.negSucc 5) (Int.negSucc 5), r3 2 (Int.ofNat 1) (Int.ofNat 1)],
  [r3 0 (Int.negSucc 1) (Int.ofNat 6), r3 1 (Int.negSucc 0) (Int.negSucc 0), r3 3 (Int.negSucc 0) (Int.negSucc 8)],
  [r3 0 (Int.negSucc 1) (Int.negSucc 1)],
  [r3 0 (Int.negSucc 0) (Int.negSucc 0), r3 2 (Int.negSucc 0) (Int.negSucc 8)],
  [r3 0 (Int.negSucc 0) (Int.negSucc 0)],
  [r3 1 (Int.negSucc 0) (Int.negSucc 8)],
  [r3 0 (Int.ofNat 4) (Int.ofNat 4), r3 1 (Int.ofNat 4) (Int.ofNat 4), r3 2 (Int.ofNat 12) (Int.negSucc 3), r3 3 (Int.negSucc 3) (Int.negSucc 3)],
  [r3 0 (Int.negSucc 2) (Int.ofNat 5), r3 1 (Int.negSucc 7) (Int.negSucc 7), r3 2 (Int.negSucc 5) (Int.negSucc 5), r3 4 (Int.ofNat 1) (Int.ofNat 9)],
  [r3 0 (Int.ofNat 1) (Int.ofNat 1), r3 1 (Int.ofNat 6) (Int.negSucc 1), r3 2 (Int.negSucc 2) (Int.negSucc 2)],
  [r3 0 (Int.negSucc 1) (Int.negSucc 1), r3 1 (Int.negSucc 2) (Int.negSucc 2), r3 3 (Int.ofNat 1) (Int.ofNat 9)],
  [r3 0 (Int.ofNat 2) (Int.negSucc 5), r3 1 (Int.negSucc 1) (Int.negSucc 1)],
  [r3 0 (Int.negSucc 0) (Int.negSucc 0), r3 2 (Int.ofNat 1) (Int.ofNat 9)],
  [r3 0 (Int.ofNat 2) (Int.ofNat 2), r3 1 (Int.negSucc 1) (Int.negSucc 1)],
  [r3 0 (Int.negSucc 0) (Int.negSucc 0), r3 2 (Int.ofNat 1) (Int.ofNat 9)],
  [r3 0 (Int.negSucc 0) (Int.negSucc 0)],
  [r3 1 (Int.ofNat 1) (Int.ofNat 9)],
  []
]
def Z_ROWS_5 : List RowLD := [[r3 0 (Int.ofNat 1) (Int.ofNat 9)]]
def Z_ROWS : List RowLD := Z_ROWS_0 ++ Z_ROWS_1 ++ Z_ROWS_2 ++ Z_ROWS_3 ++ Z_ROWS_4 ++ Z_ROWS_5

end C71a
