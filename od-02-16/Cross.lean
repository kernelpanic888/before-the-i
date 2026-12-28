import Examples
open OD.Influence

def parseRows : List Nat → Log Nat
  | a :: q :: y :: xs => ⟨a,q,y⟩ :: parseRows xs
  | _ => []

def num (x : Option Nat) : String := match x with | none => "-" | some n => toString n
def flag (x : Bool) : String := if x then "1" else "0"
def verdict (t : Log Nat) (k : Nat) : String :=
  match judge t k with
  | .invalidBudget => "!"
  | .inconsistent => "X"
  | .influence => "Y"
  | .internalPossible => "E"

def readCase (t : Log Nat) : String :=
  let r := if checkCode t id then minimum t else none
  let v := (verdict t 1) ++ (verdict t 2) ++ (verdict t 3)
  let ext := num (r.map (fun x => ceilDiv x 2))
  let a := flag (discover t alternatives)
  let b := flag (discover t (onlyTwo :: alternatives))
  let c := flag (discover t [])
  String.intercalate " " [num r, v, ext, num (firstEvidence t 2), a++b++c]

def main (args : List String) : IO Unit := do
  let text ← IO.FS.readFile (args.headD "cases.txt")
  for line in text.splitOn "\n" do
    if line == "" then continue
    let ns := line.toList.tail.map (fun x => x.toNat - 48)
    if ns.length % 3 != 0 then throw (IO.userError "incomplete row")
    IO.println (readCase (parseRows ns))
