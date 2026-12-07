use {litesvm::LiteSVM, solana_address::Address, solana_instruction::Instruction, solana_keypair::Keypair, solana_message::Message, solana_signer::Signer, solana_transaction::Transaction};
/// Lets the transaction use 1.4M compute units.
fn limit() -> Instruction {
    let n = 1_400_000u32.to_le_bytes();
    Instruction { program_id: solana_address::address!("ComputeBudget111111111111111111111111111111"), accounts: vec![], data: vec![2, n[0], n[1], n[2], n[3]] }
}
/// `runner tx <payer keyfile> <program> <blockhash>`: prints a signed transaction (hex) that calls the program. No accounts, no data.
fn tx(a: &[String]) {
    let raw = std::fs::read_to_string(&a[0]).unwrap();
    let bytes: Vec<u8> = raw.trim().trim_matches(|c| c == '[' || c == ']').split(',').map(|x| x.trim().parse().unwrap()).collect();
    let payer = Keypair::try_from(&bytes[..]).unwrap();
    let ix = Instruction { program_id: a[1].parse().unwrap(), accounts: vec![], data: vec![] };
    let mut msg = Message::new(&[limit(), ix], Some(&payer.pubkey()));
    msg.recent_blockhash = a[2].parse().unwrap();
    let m = msg.serialize();
    let sig = payer.sign_message(&m);
    println!("{}", [vec![1u8], sig.as_ref().to_vec(), m].concat().iter().map(|b| format!("{b:02x}")).collect::<String>());
}
fn main() {
    let args: Vec<String> = std::env::args().skip(1).collect();
    if args.first().map(|s| s == "tx").unwrap_or(false) { return tx(&args[1..]); }
    for path in std::env::args().skip(1) {
        let so = std::fs::read(&path).unwrap();
        let mut svm = LiteSVM::new();
        let (payer, id) = (Keypair::new(), Address::new_unique());
        svm.airdrop(&payer.pubkey(), 1_000_000_000).unwrap();
        svm.add_program(id, &so).unwrap();
        let ix = Instruction { program_id: id, accounts: vec![], data: vec![] };
        let tx = Transaction::new(&[&payer], Message::new(&[limit(), ix], Some(&payer.pubkey())), svm.latest_blockhash());
        let name = path.rsplit('/').next().unwrap().to_string();
        match svm.send_transaction(tx) {
            Ok(m) => println!("ACCEPT {name} {} bytes, {} CU\n  {}", so.len(), m.compute_units_consumed, m.logs.join("\n  ")),
            Err(e) => println!("REJECT {name}: {:?} ({} CU)", e.err, e.meta.compute_units_consumed),
        }
    }
}
